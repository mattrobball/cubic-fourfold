module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.RelativeProj.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

theorem symmetricPowerPullback_unit_aux {Y : Scheme} : ∀ {P' : Scheme} (g : P' ⟶ Y) (E : Y.Modules) (n : ℕ) (W' : Y.Opens)
      (x : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) E.val (op W')).symmetricPower n),
      ((Scheme.Modules.pullbackSymmetricPowerComparison g n).app E).val.app (op (g ⁻¹ᵁ W'))
          (g.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj E) W'
            (PresheafOfModules.Hom.app' (R := Y.presheaf)
              (SheafOfModules.symmetricPowerUnit n E) (op W') x)) =
        PresheafOfModules.Hom.app' (R := P'.presheaf)
          (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback g).obj E)) (op (g ⁻¹ᵁ W'))
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (op W')).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) E.val (op W'))
              (PresheafOfModulesOfCommRing.obj (R := P'.presheaf)
                ((Scheme.Modules.pullback g).obj E).val (op (g ⁻¹ᵁ W')))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app E).val.app (op W'))) n x) := by
    intro P' g E n W' x
    rw [Scheme.Modules.pullbackSymmetricPowerComparison_eq]
    exact (congrArg (fun t ↦ ((SheafOfModules.pullbackSymmetricPowerComparison
        (Scheme.Modules.pullbackPushforwardAdjunction g) n).app E).val.app (op (g ⁻¹ᵁ W')) t)
      ((Scheme.Hom.pullbackSections_apply g ((SheafOfModules.symmetricPower Y.sheaf n).obj E) W'
        (PresheafOfModules.Hom.app' (R := Y.presheaf)
          (SheafOfModules.symmetricPowerUnit n E) (op W') x)).trans
        (congrArg (fun t ↦ Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
            g).unit.app ((SheafOfModules.symmetricPower Y.sheaf n).obj E)) W' t)
          (SheafOfModules.symmetricPowerUnit_app (R := Y.sheaf) n E (op W') x)))).trans
      ((SheafOfModules.pullbackSymmetricPowerComparison_app_val_app_unit
        (Scheme.Modules.pullbackPushforwardAdjunction g) n E (op W') x).trans
        (SheafOfModules.symmetricPowerUnit_app (R := P'.sheaf) n
          ((Scheme.Modules.pullback g).obj E) (op (g ⁻¹ᵁ W')) _).symm)

theorem symmetricPowerUnit_sectionsIso_aux : ∀ {X : Scheme} (M : X.Modules) [SheafOfModules.IsQuasicoherent M]
      (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U) (n : ℕ)
      (z : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n),
      PresheafOfModules.Hom.app' (R := X.presheaf) (SheafOfModules.symmetricPowerUnit n M)
          (op U) z =
        (Scheme.Modules.symmetricPowerSectionsIso M hU n).hom z := by
    intro X M _ U hU n z
    exact (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) n M (op U) z).trans
      (Scheme.Modules.symmetricPowerSectionsIso_hom_apply M hU n z).symm

theorem symmetricPowerSections_unit_aux {Y : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens) (hW : AlgebraicGeometry.IsAffineOpen W) : ∀ (n : ℕ) (s' : Γ(((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj), W)),
      PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit n D.obj)
          (op W) ((Scheme.Modules.symmetricPowerSectionsIso D.obj hW n).inv s') = s' := by
    intro n s'
    exact (symmetricPowerUnit_sectionsIso_aux D.obj W hW n _).trans
      (Iso.inv_hom_id_apply (Scheme.Modules.symmetricPowerSectionsIso D.obj hW n) s')

theorem symmetricPower_map_coe_aux : ∀ {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (n : ℕ)
      (y : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n),
      (((PresheafOfModulesOfCommRing.symmetricPower n).map φ.val).app' (op U) y).val =
        SymmetricAlgebra.map Γ(X, U) ((Scheme.Modules.sectionsFunctor U).map φ).hom y.val := by
    intro X M N φ U n y
    rw [PresheafOfModules.Hom.app', PresheafOfModulesOfCommRing.symmetricPower_map_app]
    exact ModuleCat.symmetricPower.coe_map_apply _ n y

theorem symmetricPowerMap_unit_aux : ∀ {X : Scheme} {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (n : ℕ)
      (y : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n),
      ((SheafOfModules.symmetricPower X.sheaf n).map φ).val.app (op U)
          (PresheafOfModules.Hom.app' (R := X.presheaf) (SheafOfModules.symmetricPowerUnit n M)
            (op U) y) =
        PresheafOfModules.Hom.app' (R := X.presheaf) (SheafOfModules.symmetricPowerUnit n N)
          (op U)
          (((PresheafOfModulesOfCommRing.symmetricPower n).map φ.val).app' (op U) y) := by
    intro X M N φ U n y
    have hnat := SheafOfModules.symmetricPowerUnit_naturality n φ
    have h := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app (op U)) hnat) y
    simp only [PresheafOfModules.Hom.app', PresheafOfModules.comp_app] at h ⊢
    exact h.symm

theorem symmetricPower_trans_q_aux {Y : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens) [∀ {P : Scheme} (g : P ⟶ Y), SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback g).obj D.obj)] : ∀ {P : Scheme} (q : P ⟶ Y)
      (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W)) (n : ℕ)
      (x : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)).symmetricPower n),
      ((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv)
        (((Scheme.Modules.pullbackSymmetricPowerComparison q n).app D.obj).app (q ⁻¹ᵁ W)
          (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
            (PresheafOfModules.Hom.app' (R := Y.presheaf)
              (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))) =
      TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) n x := by
    intro P q hWq n x
    have hsec : (((Scheme.Modules.pullbackSymmetricPowerComparison q n).app D.obj).app (q ⁻¹ᵁ W)
        (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))) =
      PresheafOfModules.Hom.app' (R := P.presheaf)
        (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback q).obj D.obj))
        (op (q ⁻¹ᵁ W))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app (op W))) n x) :=
      symmetricPowerPullback_unit_aux q D.obj n W x
    rw [hsec, symmetricPowerUnit_sectionsIso_aux ((Scheme.Modules.pullback q).obj D.obj) (q ⁻¹ᵁ W) hWq n _]
    exact Iso.hom_inv_id_apply
      (Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n) _

theorem symmetricPower_trans_a_aux {Y : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens) [∀ {P : Scheme} (g : P ⟶ Y), SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback g).obj D.obj)] : ∀ {P : Scheme} (a q : P ⟶ Y) (h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)
      (φ : (Scheme.Modules.pullback a).obj D.obj ⟶ (Scheme.Modules.pullback q).obj D.obj)
      (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W)) (n : ℕ)
      (x : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)).symmetricPower n),
      (((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf n).map φ) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackSymmetricPowerComparison a n).app D.obj).app (q ⁻¹ᵁ W)
            (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W (q ⁻¹ᵁ W) h
              (PresheafOfModules.Hom.app' (R := Y.presheaf)
                (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x)))))).val =
      SymmetricAlgebra.map Γ(P, q ⁻¹ᵁ W) (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom)
        (SymmetricAlgebra.mapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h).op))
          (SymmetricAlgebra.mapₛₗ
            ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)))
            x.val)) := by
    intro P a q h φ hWq n x
    have step1 : a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
        (q ⁻¹ᵁ W) h
        (PresheafOfModules.Hom.app' (R := Y.presheaf) (SheafOfModules.symmetricPowerUnit n D.obj)
          (op W) x) =
      (((SheafOfModules.symmetricPower Y.sheaf n ⋙ Scheme.Modules.pullback a).obj
          D.obj).presheaf.map (homOfLE h).op)
        (a.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x)) :=
      Scheme.Hom.pullbackSectionsLE_apply a _ W _ h _
    have step3 : (((Scheme.Modules.pullbackSymmetricPowerComparison a n).app D.obj).app (a ⁻¹ᵁ W)
        (a.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))) =
      PresheafOfModules.Hom.app' (R := P.presheaf)
        (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
        (op (a ⁻¹ᵁ W))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
            (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
            (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
              ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x) :=
      symmetricPowerPullback_unit_aux a D.obj n W x
    have step24 : (((Scheme.Modules.pullbackSymmetricPowerComparison a n).app D.obj).app (q ⁻¹ᵁ W)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W (q ⁻¹ᵁ W) h
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))) =
      (((SheafOfModules.symmetricPower P.sheaf n).obj
          ((Scheme.Modules.pullback a).obj D.obj)).val.map (homOfLE h).op)
        (PresheafOfModules.Hom.app' (R := P.presheaf)
          (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
          (op (a ⁻¹ᵁ W))
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x)) := by
      exact (congrArg _ step1).trans
        ((Scheme.Modules.Hom.naturality_apply
          ((Scheme.Modules.pullbackSymmetricPowerComparison a n).app D.obj) (homOfLE h)
          (a.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
            (PresheafOfModules.Hom.app' (R := Y.presheaf)
              (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))).trans
          (congrArg _ step3))
    have step4 : (((SheafOfModules.symmetricPower P.sheaf n).obj
          ((Scheme.Modules.pullback a).obj D.obj)).val.map (homOfLE h).op)
        (PresheafOfModules.Hom.app' (R := P.presheaf)
          (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
          (op (a ⁻¹ᵁ W))
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x)) =
      PresheafOfModules.Hom.app' (R := P.presheaf)
        (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
        (op (q ⁻¹ᵁ W))
        ((((PresheafOfModulesOfCommRing.symmetricPower n).obj
            ((Scheme.Modules.pullback a).obj D.obj).val).map (homOfLE h).op)
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ ((ModuleCat.semilinearMapAddEquiv
              ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
              (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
              (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x)) :=
      (PresheafOfModules.naturality_apply
        (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
        (homOfLE h).op _).symm
    have step5 : ∀ z : (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W))).symmetricPower n,
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf n).map φ) (q ⁻¹ᵁ W))
          (PresheafOfModules.Hom.app' (R := P.presheaf)
            (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback a).obj D.obj))
            (op (q ⁻¹ᵁ W)) z) =
        PresheafOfModules.Hom.app' (R := P.presheaf)
          (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback q).obj D.obj))
          (op (q ⁻¹ᵁ W))
          (((PresheafOfModulesOfCommRing.symmetricPower n).map φ.val).app' (op (q ⁻¹ᵁ W)) z) :=
      fun z => symmetricPowerMap_unit_aux φ (q ⁻¹ᵁ W) n z
    have hσ : ∀ w : (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W))).symmetricPower n,
        ((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv)
          (PresheafOfModules.Hom.app' (R := P.presheaf)
            (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback q).obj D.obj))
            (op (q ⁻¹ᵁ W)) w) = w := by
      intro w
      rw [symmetricPowerUnit_sectionsIso_aux ((Scheme.Modules.pullback q).obj D.obj) (q ⁻¹ᵁ W) hWq n w]
      exact Iso.hom_inv_id_apply _ _
    simp only [step24, step4]
    exact (congrArg Subtype.val ((congrArg (fun u =>
      (Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj)
        hWq n).inv u) (step5 ((((PresheafOfModulesOfCommRing.symmetricPower n).obj
              ((Scheme.Modules.pullback a).obj D.obj).val).map (homOfLE h).op)
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
              ((ModuleCat.semilinearMapAddEquiv
                  ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
                  (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
                  (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                    ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
                (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x)))).trans (hσ
      (((PresheafOfModulesOfCommRing.symmetricPower n).map φ.val).app' (op (q ⁻¹ᵁ W))
        ((((PresheafOfModulesOfCommRing.symmetricPower n).obj
              ((Scheme.Modules.pullback a).obj D.obj).val).map (homOfLE h).op)
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
              ((ModuleCat.semilinearMapAddEquiv
                  ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
                  (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
                  (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                    ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
                (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x)))))).trans
      ((symmetricPower_map_coe_aux φ (q ⁻¹ᵁ W) n ((((PresheafOfModulesOfCommRing.symmetricPower n).obj
              ((Scheme.Modules.pullback a).obj D.obj).val).map (homOfLE h).op)
            (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
              ((ModuleCat.semilinearMapAddEquiv
                  ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
                  (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
                  (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
                    ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
                (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W))) n x))).trans
        (congrArg _ ((PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply n _
          (homOfLE h).op _).trans
          (congrArg _ (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n x)))))

theorem symmetricPowerSections_smul_aux {Y : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens) [∀ {P : Scheme} (g : P ⟶ Y), SheafOfModules.IsQuasicoherent ((Scheme.Modules.pullback g).obj D.obj)] : ∀ {P : Scheme} (q : P ⟶ Y)
      (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W)) (n : ℕ) (c : Γ(P, q ⁻¹ᵁ W))
      (z : (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W))).symmetricPower n),
      ((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv)
        (c • PresheafOfModules.Hom.app' (R := P.presheaf)
          (SheafOfModules.symmetricPowerUnit n ((Scheme.Modules.pullback q).obj D.obj))
          (op (q ⁻¹ᵁ W)) z) = c • z := by
    intro P q hWq n c z
    rw [symmetricPowerUnit_sectionsIso_aux ((Scheme.Modules.pullback q).obj D.obj) (q ⁻¹ᵁ W) hWq n z]
    exact (LinearMap.map_smul
      (((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv).hom)
      c _).trans
      (congrArg (c • ·) (Iso.hom_inv_id_apply
        (Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n) z))

end HodgeAtoms

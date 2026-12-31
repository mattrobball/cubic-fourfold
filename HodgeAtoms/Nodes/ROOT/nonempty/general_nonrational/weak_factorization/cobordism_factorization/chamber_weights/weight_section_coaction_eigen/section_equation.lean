module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.symmetric_power_pullback_aux
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- Reading the pullback comparison of a pulled-back sheafified tensor in the symmetric
algebra of the pulled-back sections is the homogeneous semilinear map induced by the
pullback unit. -/
theorem symmetricPowerTransQ_coe {Y : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens)
    [∀ {P : Scheme} (g : P ⟶ Y), SheafOfModules.IsQuasicoherent
      ((Scheme.Modules.pullback g).obj D.obj)] {P : Scheme} (q : P ⟶ Y)
    (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W)) (n : ℕ)
    (x : (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)).symmetricPower n) :
    (((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj D.obj) hWq n).inv
      (((Scheme.Modules.pullbackSymmetricPowerComparison q n).app D.obj).app (q ⁻¹ᵁ W)
        (q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf n).obj D.obj) W
          (PresheafOfModules.Hom.app' (R := Y.presheaf)
            (SheafOfModules.symmetricPowerUnit n D.obj) (op W) x))))).val =
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
        ((ModuleCat.semilinearMapAddEquiv
          ((TauCeti.SheafOfModules.commRingCatHom q.toRingCatSheafHom).app (op W)).hom
          (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
          (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
            ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app D.obj).val.app
            (op W))) n x).val :=
  congrArg Subtype.val (symmetricPower_trans_q_aux D W q hWq n x)

/-- The action-side transport in the symmetric algebra over the projection pullback is
the semilinear symmetric algebra map of any semilinear map agreeing with it on scalars
and on sections. -/
theorem symmetricPowerTransA_mapₛₗ {Y P : Scheme} (D : QuasicoherentSheaf Y) (W : Y.Opens)
    (a q : P ⟶ Y) (h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)
    (φ : (Scheme.Modules.pullback a).obj D.obj ⟶ (Scheme.Modules.pullback q).obj D.obj)
    {σ : Γ(Y, W) →+* Γ(P, q ⁻¹ᵁ W)}
    (lam : ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)) →ₛₗ[σ]
      ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj D.obj).val (op (q ⁻¹ᵁ W))))
    (hσ : ∀ b : Γ(Y, W),
      (P.presheaf.map (homOfLE h).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom b) =
        σ b)
    (hlam : ∀ m : Γ(D.obj, W),
      φ.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE D.obj W (q ⁻¹ᵁ W) h m) = lam m)
    (y : SymmetricAlgebra Γ(Y, W)
      ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))) :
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
              (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app
                (op W)))
            y)) =
      SymmetricAlgebra.mapₛₗ lam y := by
  set ψa1 : ((PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)) →ₛₗ[
      ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom]
      (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))) :=
    (ModuleCat.semilinearMapAddEquiv
      ((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom
      (PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W))
      (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))).symm
      (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app D.obj).val.app (op W)) with hψa1def
  set ψa2 : ((PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W))) →ₛₗ[
      (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op))]
      (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))) :=
    (ModuleCat.semilinearMapAddEquiv
      (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op))
      (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (a ⁻¹ᵁ W)))
      (PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W)))).symm
      (((Scheme.Modules.pullback a).obj D.obj).val.map (homOfLE h).op) with hψa2def
  have hψ : ∀ m : Γ(D.obj, W), ψa2 (ψa1 m) =
      a.pullbackSectionsLE D.obj W (q ⁻¹ᵁ W) h m := by
    intro m
    have e1 : ψa1 m = a.pullbackSections D.obj W m := by
      rw [hψa1def]
      exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ m).trans
        (Scheme.Hom.pullbackSections_apply a D.obj W m).symm
    have e2 : ∀ x : Γ((Scheme.Modules.pullback a).obj D.obj, a ⁻¹ᵁ W),
        ψa2 x = ((Scheme.Modules.pullback a).obj D.obj).presheaf.map (homOfLE h).op x := by
      intro x
      rw [hψa2def]
      exact ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ x
    rw [e1, e2]
    exact (Scheme.Hom.pullbackSectionsLE_apply a D.obj W (q ⁻¹ᵁ W) h m).symm
  have hcomp : ∀ m : Γ(D.obj, W),
      (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom) (ψa2 (ψa1 m)) = lam m := by
    intro m
    rw [hψ m]
    exact hlam m
  have hmap : ∀ z : SymmetricAlgebra Γ(P, q ⁻¹ᵁ W)
        ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
          ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W))),
      (SymmetricAlgebra.map Γ(P, q ⁻¹ᵁ W)
          (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom)) z =
        SymmetricAlgebra.mapₛₗ
          (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom) z :=
    fun z => DFunLike.congr_fun (SymmetricAlgebra.mapₛₗ_eq_map _).symm z
  rw [hmap]
  haveI : RingHomCompTriple
      (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom)
      (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op))
      ((CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op)).comp
        (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom)) :=
    ⟨rfl⟩
  set ψa : ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf) D.obj.val (op W)) →ₛₗ[
      (CommRingCat.Hom.hom (P.presheaf.map (homOfLE h).op)).comp
        (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom)]
      ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback a).obj D.obj).val (op (q ⁻¹ᵁ W))) :=
    ψa2.comp ψa1 with hψadef
  have h1 : SymmetricAlgebra.mapₛₗ ψa2 (SymmetricAlgebra.mapₛₗ ψa1 y) =
      SymmetricAlgebra.mapₛₗ ψa y := by
    have hc := SymmetricAlgebra.mapₛₗ_comp_mapₛₗ ψa1 ψa2 ψa
      (fun r => rfl) (fun m => by rw [hψadef, LinearMap.comp_apply])
    simp only [← RingHom.comp_apply, hc]
  have h2 : SymmetricAlgebra.mapₛₗ
        (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom)
        (SymmetricAlgebra.mapₛₗ ψa y) =
      SymmetricAlgebra.mapₛₗ lam y := by
    have hc := SymmetricAlgebra.mapₛₗ_comp_mapₛₗ ψa
      (((Scheme.Modules.sectionsFunctor (q ⁻¹ᵁ W)).map φ).hom) lam
      (fun r => hσ r) (fun m => by rw [hψadef, LinearMap.comp_apply]; exact hcomp m)
    exact DFunLike.congr_fun hc y
  rw [h1, h2]

/-- Reading the pullback comparison of a pulled-back section of the second symmetric
power in the symmetric algebra is the semilinear symmetric algebra map of the pullback
of sections. -/
theorem symmetricPowerTransQ_mapₛₗ {Y P : Scheme} (E : Y.Modules) [E.IsQuasicoherent]
    (W : Y.Opens) (hW : AlgebraicGeometry.IsAffineOpen W) (q : P ⟶ Y)
    (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W))
    (ψM : Γ(E, W) →ₛₗ[(q.app W).hom] Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W))
    (hψM : ∀ m : Γ(E, W), ψM m = q.pullbackSections E W m)
    (ψN : ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((SheafOfModules.symmetricPower Y.sheaf 2).obj E).val (op W)) →ₛₗ[(q.app W).hom]
      ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj
          ((SheafOfModules.symmetricPower Y.sheaf 2).obj E)).val (op (q ⁻¹ᵁ W))))
    (hψN : ∀ n : Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W),
      ψN n = q.pullbackSections ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W n)
    (n : Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W)) :
    ((((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj E) hWq 2).inv
        (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (ψN n))).val :
        SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W))) =
      SymmetricAlgebra.mapₛₗ ψM
        ((((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n).val) :
          SymmetricAlgebra Γ(Y, W) Γ(E, W)) := by
  have hunit : PresheafOfModules.Hom.app' (R := Y.presheaf)
      (SheafOfModules.symmetricPowerUnit 2 E) (op W)
        ((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n) = n :=
    symmetricPowerSections_unit_aux ⟨E, inferInstance⟩ W hW 2 n
  rw [hψN n, ← hunit]
  exact (symmetricPowerTransQ_coe ⟨E, inferInstance⟩ W q hWq 2
    ((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n)).trans (by
    rw [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply]
    congr 1
    congr 1
    apply LinearMap.ext
    intro m
    exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply _ _ _ _ m).trans
      ((Scheme.Hom.pullbackSections_apply q E W m).symm.trans (hψM m).symm)
    exact (congrArg (fun x => ((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv x).val)
      hunit).symm)


/-- Reading the linearized pullback comparison of a section of the second symmetric
power in the symmetric algebra is the semilinear symmetric algebra map of the
linearized pullback. -/
theorem symmetricPowerTransA_mapₛₗ_two {Y P : Scheme} (E : Y.Modules) [E.IsQuasicoherent]
    (W : Y.Opens) (hW : AlgebraicGeometry.IsAffineOpen W) (a q : P ⟶ Y)
    (hle : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W) (hWq : AlgebraicGeometry.IsAffineOpen (q ⁻¹ᵁ W))
    (Lh : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (L2h : (Scheme.Modules.pullback a).obj ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶
      (Scheme.Modules.pullback q).obj ((SheafOfModules.symmetricPower Y.sheaf 2).obj E))
    (hL2 : L2h = ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E) ≫
      (SheafOfModules.symmetricPower P.sheaf 2).map Lh ≫
      inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E))
    {σ : Γ(Y, W) →+* Γ(P, q ⁻¹ᵁ W)}
    (lamM : Γ(E, W) →ₛₗ[σ] Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W))
    (hσ : ∀ b : Γ(Y, W),
      (P.presheaf.map (homOfLE hle).op).hom
          (((TauCeti.SheafOfModules.commRingCatHom a.toRingCatSheafHom).app (op W)).hom b) =
        σ b)
    (hlamM : ∀ m : Γ(E, W),
      lamM m = Lh.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE E W (q ⁻¹ᵁ W) hle m))
    (lamN : ↥(PresheafOfModulesOfCommRing.obj (R := Y.presheaf)
        ((SheafOfModules.symmetricPower Y.sheaf 2).obj E).val (op W)) →ₛₗ[σ]
      ↥(PresheafOfModulesOfCommRing.obj (R := P.presheaf)
        ((Scheme.Modules.pullback q).obj
          ((SheafOfModules.symmetricPower Y.sheaf 2).obj E)).val (op (q ⁻¹ᵁ W))))
    (hlamN : ∀ n : Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W),
      lamN n = L2h.app (q ⁻¹ᵁ W)
        (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W (q ⁻¹ᵁ W) hle n))
    (n : Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W)) :
    ((((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj E) hWq 2).inv
        (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app (q ⁻¹ᵁ W) (lamN n))).val) :
        SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W)) =
      SymmetricAlgebra.mapₛₗ lamM
        ((((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n).val) :
          SymmetricAlgebra Γ(Y, W) Γ(E, W)) := by
  have happ : ∀ {Z : Scheme} {M N K : Z.Modules} {U : Z.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (x : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U x =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U x) := by
    intro Z M N K U φ ψ x
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have hunit : PresheafOfModules.Hom.app' (R := Y.presheaf)
      (SheafOfModules.symmetricPowerUnit 2 E) (op W)
        ((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n) = n :=
    symmetricPowerSections_unit_aux ⟨E, inferInstance⟩ W hW 2 n
  rw [hlamN n, hL2]
  have hfin : ((((Scheme.Modules.symmetricPowerSectionsIso ((Scheme.Modules.pullback q).obj E) hWq 2).inv
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E).app (q ⁻¹ᵁ W)
            (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W
              (q ⁻¹ᵁ W) hle n)))).val) :
        SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W)) =
      SymmetricAlgebra.mapₛₗ lamM
        ((((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n).val) :
          SymmetricAlgebra Γ(Y, W) Γ(E, W)) := by
    refine (congrArg (fun s => ((((Scheme.Modules.symmetricPowerSectionsIso
        ((Scheme.Modules.pullback q).obj E) hWq 2).inv
        (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E).app (q ⁻¹ᵁ W)
            (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W
              (q ⁻¹ᵁ W) hle s)))).val) :
        SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W))) hunit.symm).trans ?_
    refine (symmetricPower_trans_a_aux ⟨E, inferInstance⟩ W a q hle Lh hWq 2
        ((Scheme.Modules.symmetricPowerSectionsIso E hW 2).inv n)).trans ?_
    exact symmetricPowerTransA_mapₛₗ ⟨E, inferInstance⟩ W a q hle Lh lamM hσ
          (fun m => (hlamM m).symm) _
  refine (congrArg (fun z => ((((Scheme.Modules.symmetricPowerSectionsIso
      ((Scheme.Modules.pullback q).obj E) hWq 2).inv
      (((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E).app
        (q ⁻¹ᵁ W) z)).val) :
      SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W)))
    ((happ ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
      ((SheafOfModules.symmetricPower P.sheaf 2).map Lh ≫
        inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E))
      (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W
        (q ⁻¹ᵁ W) hle n)).trans
      (happ ((SheafOfModules.symmetricPower P.sheaf 2).map Lh)
        (inv ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E))
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
          (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W
            (q ⁻¹ᵁ W) hle n))))).trans ?_
  refine Eq.trans ?_ hfin
  exact congrArg (fun z => ((((Scheme.Modules.symmetricPowerSectionsIso
      ((Scheme.Modules.pullback q).obj E) hWq 2).inv z).val) :
      SymmetricAlgebra Γ(P, q ⁻¹ᵁ W) Γ(((Scheme.Modules.pullback q).obj E), q ⁻¹ᵁ W)))
    (congrArg (fun φ => Scheme.Modules.Hom.app φ (q ⁻¹ᵁ W)
      (Scheme.Modules.Hom.app ((SheafOfModules.symmetricPower P.sheaf 2).map Lh) (q ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E).app (q ⁻¹ᵁ W)
          (a.pullbackSectionsLE ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) W
            (q ⁻¹ᵁ W) hle n)))) (IsIso.inv_hom_id _))


end HodgeAtoms

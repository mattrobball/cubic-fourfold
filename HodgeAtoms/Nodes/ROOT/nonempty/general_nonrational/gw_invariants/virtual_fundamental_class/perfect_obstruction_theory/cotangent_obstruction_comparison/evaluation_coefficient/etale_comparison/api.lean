module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.descend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
/-!
# Étale comparison of a Zariski model
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A finite locally free module on the small étale site is the realization of each of its
Zariski models. -/
theorem exists_chartEtaleComparison (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (hE : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing P)) E)
    (r : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P E) :
    ∃ θ : (normalChartEtaleModule P).obj N ≅ E,
      isChartEtaleModuleComparison P N E r θ.hom := by
  -- The Zariski model `M` of `E` given by the finite locally free case.
  obtain ⟨M, hMfl, ⟨e⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree P E hE
  have hfp : M.IsFinitePresentation := hMfl.2
  have hMqc : M.IsQuasicoherent := inferInstance
  -- The model isomorphism `r_M` of `E` against `M`, with its comparison property.
  obtain ⟨r_M, hcmp_M⟩ := exists_chartEtaleModel P M hMqc E e
  simp only [isChartEtaleModuleComparison] at hcmp_M
  -- Descend `r⁻¹ ≫ r_M` and `r_M⁻¹ ≫ r` to maps between the native modules.
  obtain ⟨a, ha⟩ := uliftModulePresheaf_descend (r.hom ≫ r_M.inv)
  obtain ⟨b, hb⟩ := uliftModulePresheaf_descend (r_M.hom ≫ r.inv)
  -- The two descended maps are inverse to each other.
  have hab : a ≫ b = 𝟙 N := by
    apply SheafOfModules.hom_ext
    show a.val ≫ b.val = 𝟙 N.val
    apply PresheafOfModules.hom_ext
    intro U
    rcases U with ⟨U⟩
    simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app]
    apply ModuleCat.hom_ext
    ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply]
    have hax := ha U x
    have hbx := hb U (a.app U x)
    have key : ULift.up (b.app U (a.app U x)) = ULift.up x := by
      have h2 : (r_M.hom ≫ r.inv).app (op U) (ULift.up (a.app U x)) =
          (r_M.hom ≫ r.inv).app (op U) ((r.hom ≫ r_M.inv).app (op U) (ULift.up x)) :=
        congrArg _ hax.symm
      have h3 : (r_M.hom ≫ r.inv).app (op U) ((r.hom ≫ r_M.inv).app (op U) (ULift.up x)) =
          ((r.hom ≫ r_M.inv) ≫ (r_M.hom ≫ r.inv)).app (op U) (ULift.up x) :=
        (ModuleCat.comp_apply _ _ _).symm.trans
          (congrArg (fun m => m (ULift.up x))
            (PresheafOfModules.comp_app (r.hom ≫ r_M.inv) (r_M.hom ≫ r.inv) (op U))).symm
      have e3 : r_M.inv ≫ r_M.hom = 𝟙 _ := Iso.inv_hom_id _
      have e4 : (r.hom ≫ r_M.inv) ≫ (r_M.hom ≫ r.inv) =
          𝟙 (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val) := by
        rw [Category.assoc, ← Category.assoc r_M.inv r_M.hom r.inv, e3,
          Category.id_comp, Iso.hom_inv_id]
      have h4 : ((r.hom ≫ r_M.inv) ≫ (r_M.hom ≫ r.inv)).app (op U) (ULift.up x) =
          ULift.up x := by
        rw [e4, PresheafOfModules.id_app]
        exact ModuleCat.id_apply _ _
      exact hbx.symm.trans (h2.trans (h3.trans h4))
    exact congrArg ULift.down key
  have hba : b ≫ a = 𝟙 M := by
    apply SheafOfModules.hom_ext
    show b.val ≫ a.val = 𝟙 M.val
    apply PresheafOfModules.hom_ext
    intro U
    rcases U with ⟨U⟩
    simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app]
    apply ModuleCat.hom_ext
    ext y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply]
    have hby := hb U y
    have hay := ha U (b.app U y)
    have key : ULift.up (a.app U (b.app U y)) = ULift.up y := by
      have h2 : (r.hom ≫ r_M.inv).app (op U) (ULift.up (b.app U y)) =
          (r.hom ≫ r_M.inv).app (op U) ((r_M.hom ≫ r.inv).app (op U) (ULift.up y)) :=
        congrArg _ hby.symm
      have h3 : (r.hom ≫ r_M.inv).app (op U) ((r_M.hom ≫ r.inv).app (op U) (ULift.up y)) =
          ((r_M.hom ≫ r.inv) ≫ (r.hom ≫ r_M.inv)).app (op U) (ULift.up y) :=
        (ModuleCat.comp_apply _ _ _).symm.trans
          (congrArg (fun m => m (ULift.up y))
            (PresheafOfModules.comp_app (r_M.hom ≫ r.inv) (r.hom ≫ r_M.inv) (op U))).symm
      have e3 : r.inv ≫ r.hom = 𝟙 _ := Iso.inv_hom_id _
      have e4 : (r_M.hom ≫ r.inv) ≫ (r.hom ≫ r_M.inv) =
          𝟙 (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj M.val) := by
        rw [Category.assoc, ← Category.assoc r.inv r.hom r_M.inv, e3,
          Category.id_comp, Iso.hom_inv_id]
      have h4 : ((r_M.hom ≫ r.inv) ≫ (r.hom ≫ r_M.inv)).app (op U) (ULift.up y) =
          ULift.up y := by
        rw [e4, PresheafOfModules.id_app]
        exact ModuleCat.id_apply _ _
      exact hay.symm.trans (h2.trans (h3.trans h4))
    exact congrArg ULift.down key
  let aIso : N ≅ M := ⟨a, b, hab, hba⟩
  -- The comparison isomorphism: realize `a` on the étale site and follow with `e`.
  refine ⟨(normalChartEtaleModule P).mapIso aIso ≪≫ e, ?_⟩
  intro W s
  -- The adjoint of the comparison isomorphism.
  have hθhom : ((normalChartEtaleModule P).mapIso aIso ≪≫ e).hom =
      (Sheaf.modulePullback.{u + 1} _ (EtaleRing P) (etaleZariskiRingedToposMorphism P)).map
        ((nativeZariskiModuleLift P).map a) ≫ e.hom := rfl
  have hā : (nativeZariskiModuleLift P).map a =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf
        ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).map
        ((nativeZariskiPresheafLift P).map a) := rfl
  have h1 := Adjunction.homEquiv_naturality_left
    (Sheaf.modulePullbackDirectImageAdjunction
      ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1) (EtaleRing P)
      (etaleZariskiRingedToposMorphism P))
    ((nativeZariskiModuleLift P).map a) e.hom
  have h2 := Adjunction.homEquiv_naturality_left
    (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
      ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj))
    ((nativeZariskiPresheafLift P).map a)
    ((Sheaf.modulePullbackDirectImageAdjunction
      ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1) (EtaleRing P)
      (etaleZariskiRingedToposMorphism P)).homEquiv
        ((nativeZariskiModuleLift P).obj M) E e.hom)
  have hT :
      (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
        ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj N) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj N) E
              (((normalChartEtaleModule P).mapIso aIso ≪≫ e).hom)) =
        ((nativeZariskiPresheafLift P).map a) ≫
          (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
            ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
            ((nativeZariskiPresheafLift P).obj M) _
            ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
              (etaleZariskiRingedToposMorphism P)).homEquiv
                ((nativeZariskiModuleLift P).obj M) E e.hom) := by
    rw [hθhom, h1, hā]
    exact h2
  have hA : ∀ x : N.val.obj (op W),
      ((nativeZariskiPresheafLift P).map a).app (op (AsSmall.equiv.functor.obj W))
          (ULift.up x) =
        ULift.up (a.app W x) := by
    intro x
    rfl
  unfold chartEtaleAdjointMap
  rw [hT]
  have hStep1 :
      ((((nativeZariskiPresheafLift P).map a) ≫
        (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app
        (op (AsSmall.equiv.functor.obj W)) (ULift.up s)) =
      (((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app (op (AsSmall.equiv.functor.obj W)))
            (((nativeZariskiPresheafLift P).map a).app (op (AsSmall.equiv.functor.obj W))
              (ULift.up s)) := by
    rw [PresheafOfModules.comp_app]
    exact ModuleCat.comp_apply _ _ _
  have hStep2 :
      ((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app (op (AsSmall.equiv.functor.obj W))
            (((nativeZariskiPresheafLift P).map a).app (op (AsSmall.equiv.functor.obj W))
              (ULift.up s)) =
      ((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app (op (AsSmall.equiv.functor.obj W))
          (ULift.up (a.app W s)) :=
    congrArg (fun t =>
      (((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app (op (AsSmall.equiv.functor.obj W))) t)
      (hA s)
  have hStep3 := hcmp_M W (a.app W s)
  have hStep4 : r_M.hom.app (op W) (ULift.up (a.app W s)) =
      r.hom.app (op W) (ULift.up s) := by
    have key : ULift.up (a.app W s) =
        (r.hom ≫ r_M.inv).app (op W) (ULift.up s) := (ha W s).symm
    have h2k : r_M.hom.app (op W) (ULift.up (a.app W s)) =
        r_M.hom.app (op W) ((r.hom ≫ r_M.inv).app (op W) (ULift.up s)) :=
      congrArg _ key
    have h3k :
        ((r.hom ≫ r_M.inv) ≫ r_M.hom).app (op W) (ULift.up s) =
        r_M.hom.app (op W) ((r.hom ≫ r_M.inv).app (op W) (ULift.up s)) :=
      (congrArg (fun m => m (ULift.up s))
        (PresheafOfModules.comp_app (r.hom ≫ r_M.inv) r_M.hom (op W))).trans
        (ModuleCat.comp_apply _ _ _)
    have e3 : r_M.inv ≫ r_M.hom = 𝟙 _ := Iso.inv_hom_id _
    have e4 : (r.hom ≫ r_M.inv) ≫ r_M.hom = r.hom := by
      rw [Category.assoc, e3, Category.comp_id]
    have h4k : ((r.hom ≫ r_M.inv) ≫ r_M.hom).app (op W) (ULift.up s) =
        r.hom.app (op W) (ULift.up s) := by
      rw [e4]
    exact h2k.trans ((h3k.symm).trans h4k)
  have cast :
      ((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 (ringCatSheaf
          ((zariskiLiftedCommRingSheaf.{u, u + 1} P).1)).obj)).homEquiv
          ((nativeZariskiPresheafLift P).obj M) _
          ((Sheaf.modulePullbackDirectImageAdjunction _ (EtaleRing P)
            (etaleZariskiRingedToposMorphism P)).homEquiv
              ((nativeZariskiModuleLift P).obj M) E e.hom)).app (op (AsSmall.equiv.functor.obj W))
          (ULift.up (a.app W s)) =
      (ConcreteCategory.hom
        ((((PresheafOfModules.sheafificationAdjunction
                    (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf P).1).obj)).homEquiv
                ((nativeZariskiPresheafLift P).obj M) ((moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E))
              ((((zariskiLiftedCommRingSheaf P).1.modulePullbackDirectImageAdjunction
                      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P)))
                      (etaleZariskiRingedToposMorphism P)).homEquiv
                  ((nativeZariskiModuleLift P).obj M) E)
                e.hom)).app
          (op (AsSmall.equiv.functor.obj W))))
      { down := (ConcreteCategory.hom (Scheme.Modules.Hom.app a W)) s } := rfl
  unfold chartEtaleAdjointMap at hStep3
  rw [cast.symm] at hStep3
  rw [hStep1]
  rw [hStep2]
  rw [hStep3]
  rw [hStep4]

end HodgeAtoms.Stack

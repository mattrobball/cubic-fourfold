module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparison_generator.api
import StacksFrontier.CategoryTheory.Sites.GlobalSections.AdjunctionVersusRestriction
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.Algebra.Homology.Ext.Basic

public noncomputable section
namespace HodgeAtoms.Stack
universe u v w
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)


/-- The module cohomology generator gives the value of the module map at one. -/
theorem moduleSheafCohomologyComparison_zero_value
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    (M : SheafOfModules.{v} R) (σ : SheafOfModules.unit R ⟶ M) :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    let F := (SheafOfModules.toSheaf R).obj M
    let x := moduleSheafCohomologyComparison R M 0 ((DerivedCategory.singleFunctor _ 0).map σ)
    ∀ V : Cᵒᵖ, F.ΓRes V (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv _ F
        (Abelian.Ext.addEquiv₀ x))) = σ.val.app V (1 : R.obj.obj V) := by
  intro F x W
  let A := Sheaf J AddCommGrpCat.{v}
  let U := SheafOfModules.toSheaf.{v} R
  let Z := AddCommGrpCat.of (ULift.{v} ℤ)
  letI : HasDerivedCategory.{v + 1} A := HasDerivedCategory.standard _
  obtain ⟨a, ha_one, ha_formula⟩ :=
    moduleSheafCohomologyComparison_generator (C := C) (J := J) R
  have hnat := (U.mapDerivedCategorySingleFunctor 0).inv.naturality σ
  have hnat' :
      (DerivedCategory.singleFunctor A 0).map (U.map σ) ≫
        (U.mapDerivedCategorySingleFunctor 0).inv.app M
      = (U.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit R) ≫
        U.mapDerivedCategory.map
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ) := by
    simpa only [Functor.comp_map] using hnat
  have hstep :
      ((U.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit R) ≫
        U.mapDerivedCategory.map
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ)) ≫
        (U.mapDerivedCategorySingleFunctor 0).hom.app M
      = (DerivedCategory.singleFunctor A 0).map (U.map σ) := by
    rw [← hnat']
    rw [Category.assoc]
    rw [Iso.inv_hom_id_app]
    exact Category.comp_id
      ((DerivedCategory.singleFunctor A 0).map (U.map σ))
  have hshift :
      ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
          (U.obj M)
      = (shiftFunctorZero' (DerivedCategory A) (0 : ℤ) (by simp)).inv.app
          ((DerivedCategory.singleFunctor A 0).obj (U.obj M)) := by
    rw [SingleFunctors.shiftIso_zero_inv_app]
    have hp : (by simp : (0 : ℤ) = 0) = rfl := Subsingleton.elim _ _
    rw [hp, shiftFunctorZero'_eq_shiftFunctorZero]
  have hP :
      ((DerivedCategory.singleFunctor A 0).map a ≫
        (U.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit R) ≫
        U.mapDerivedCategory.map
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ) ≫
        (U.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
        ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
          (U.obj M)
      = ShiftedHom.mk₀ (0 : ℤ) (by simp)
          ((DerivedCategory.singleFunctor A 0).map (a ≫ U.map σ)) := by
    calc
      ((DerivedCategory.singleFunctor A 0).map a ≫
        (U.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit R) ≫
        U.mapDerivedCategory.map
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ) ≫
        (U.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
        ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
          (U.obj M)
        = (DerivedCategory.singleFunctor A 0).map a ≫
            (((U.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit R) ≫
              U.mapDerivedCategory.map
                ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ)) ≫
              (U.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
            ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
              (U.obj M) := by
            simp only [Category.assoc]
      _ = (DerivedCategory.singleFunctor A 0).map a ≫
            (DerivedCategory.singleFunctor A 0).map (U.map σ) ≫
            ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
              (U.obj M) := by
            rw [hstep]
      _ = (DerivedCategory.singleFunctor A 0).map (a ≫ U.map σ) ≫
            ((DerivedCategory.singleFunctors A).shiftIso (0 : ℤ) 0 0 (by simp)).inv.app
              (U.obj M) := by
            rw [Functor.map_comp]
            simp only [Category.assoc]
      _ = ShiftedHom.mk₀ (0 : ℤ) (by simp)
            ((DerivedCategory.singleFunctor A 0).map (a ≫ U.map σ)) := by
            simp only [ShiftedHom.mk₀]
            rw [hshift]
  have hx_eq :
      moduleSheafCohomologyComparison R M 0
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ)
        = Abelian.Ext.mk₀ (a ≫ U.map σ) := by
    rw [ha_formula M 0
      ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ)]
    apply Abelian.Ext.homEquiv.injective
    rw [Equiv.apply_symm_apply]
    change _ = (Abelian.Ext.mk₀ (a ≫ U.map σ)).hom
    rw [Abelian.Ext.mk₀_hom]
    exact hP
  have hxval :
      Abelian.Ext.addEquiv₀
        (moduleSheafCohomologyComparison R M 0
          ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ))
        = a ≫ U.map σ := by
    rw [hx_eq]
    exact Abelian.Ext.addEquiv₀_mk₀ (a ≫ U.map σ)
  change F.ΓRes W (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv Z F
        (Abelian.Ext.addEquiv₀
          (moduleSheafCohomologyComparison R M 0
            ((DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).map σ))))) =
    σ.val.app W (1 : R.obj.obj W)
  rw [hxval]
  let s := (constantSheafΓAdj J AddCommGrpCat.{v}).homEquiv Z F (a ≫ U.map σ)
  have hΓ := Stacks.CategoryTheory.Sheaf.constantSheafΓAdj_homEquiv_symm_app
    (J := J) (A := AddCommGrpCat.{v}) (F := F) (s := s) (U := W)
  have hΓ' :
      ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
        ((Functor.const Cᵒᵖ).obj Z) F (a ≫ U.map σ)).app W
        = s ≫ F.ΓRes W := by
    simpa [s] using hΓ
  have hnatAdj := CategoryTheory.Adjunction.homEquiv_naturality_right
    (sheafificationAdjunction J AddCommGrpCat.{v})
    (X := ((Functor.const Cᵒᵖ).obj Z))
    (Y := U.obj (SheafOfModules.unit R)) (Y' := F)
    a (U.map σ)
  have hnatAdjApply :
      (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj Z) F (a ≫ U.map σ)).app W) (ULift.up 1)
        = (((sheafToPresheaf J AddCommGrpCat.{v}).map (U.map σ)).app W)
            ((((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
              ((Functor.const Cᵒᵖ).obj Z) (U.obj (SheafOfModules.unit R)) a).app W)
                (ULift.up 1)) := by
    exact congrArg (fun η => η.app W (ULift.up 1)) hnatAdj
  have hσmap :
      (((sheafToPresheaf J AddCommGrpCat.{v}).map (U.map σ)).app W)
        (1 : R.obj.obj W) = σ.val.app W (1 : R.obj.obj W) := by
    change (((SheafOfModules.toSheaf R).map σ).hom.app W)
      (1 : R.obj.obj W) = σ.val.app W (1 : R.obj.obj W)
    rw [SheafOfModules.toSheaf_map_hom]
    simp only [Functor.comp_map, SheafOfModules.forget_map]
    exact PresheafOfModules.toPresheaf_map_app_apply σ.val W (1 : R.obj.obj W)
  have h1 :
      F.ΓRes W (AddCommGrpCat.uliftZMultiplesAddEquiv _ s)
        = (s ≫ F.ΓRes W) (ULift.up 1) :=
    ((AddCommGrpCat.uliftZMultiplesAddEquiv_comp s (F.ΓRes W)).symm).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq (s ≫ F.ΓRes W))
  have h2 :
      (s ≫ F.ΓRes W) (ULift.up 1)
        = (((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
            ((Functor.const Cᵒᵖ).obj Z) F (a ≫ U.map σ)).app W) (ULift.up 1) := by
    rw [← hΓ']
  have h4 :
      (((sheafToPresheaf J AddCommGrpCat.{v}).map (U.map σ)).app W)
        ((((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
          ((Functor.const Cᵒᵖ).obj Z) (U.obj (SheafOfModules.unit R)) a).app W)
            (ULift.up 1)) = σ.val.app W (1 : R.obj.obj W) := by
    rw [ha_one W, hσmap]
  exact h1.trans (h2.trans (hnatAdjApply.trans h4))

end HodgeAtoms.Stack

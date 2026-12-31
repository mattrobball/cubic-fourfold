module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.restriction.api
import StacksFrontier.CategoryTheory.Sites.GlobalSections.AdjunctionVersusRestriction
import StacksFrontier.Cotangent.Spaces.ConstantBaseRingPresheaf
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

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


/-- Restriction and coefficient change in degree zero act on the original section. -/
theorem restrictEtaleCohomology_zero_value
    (X : AlgSpace.{u}) (F : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) (G : Sheaf (Et X) AddCommGrpCat.{u + 1}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∀ (e : (r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (Et X) K).obj F ⟶ G)
      (x : Sheaf.H F 0) (A : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun Q : SchemeChartEtaleObjectData S => Q.object)),
      let y := Sheaf.H.map e 0 (restrictEtaleCohomologyToSchemeCharts X F 0 x)
      G.ΓRes (op A) (AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ G
          (Abelian.Ext.addEquiv₀ y))) =
      e.hom.app (op A) (F.ΓRes (op A.object) (AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafΓAdj K AddCommGrpCat.{u + 1}).homEquiv _ F
          (Abelian.Ext.addEquiv₀ x)))) := by
  intro S K r e x A
  have _ : r.IsDenseSubsite (Et X) K := schemeChartsDense X
  let _ : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let _ : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let Z : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let R := r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (Et X) K
  let κ : (constantSheaf (Et X) AddCommGrpCat.{u + 1}).obj Z ≅
      R.obj ((constantSheaf K AddCommGrpCat.{u + 1}).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility (Et X) K r
      AddCommGrpCat.{u + 1}).app ((Functor.const _).obj Z)
  let fx : (constantSheaf K AddCommGrpCat.{u + 1}).obj Z ⟶ F := Abelian.Ext.addEquiv₀ x
  let y := Sheaf.H.map e 0 (restrictEtaleCohomologyToSchemeCharts X F 0 x)
  let fy : (constantSheaf (Et X) AddCommGrpCat.{u + 1}).obj Z ⟶ G := Abelian.Ext.addEquiv₀ y
  let sx : Z ⟶ (Sheaf.Γ K AddCommGrpCat.{u + 1}).obj F :=
    (constantSheafΓAdj K AddCommGrpCat.{u + 1}).homEquiv Z F fx
  let sy : Z ⟶ (Sheaf.Γ (Et X) AddCommGrpCat.{u + 1}).obj G :=
    (constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv Z G fy
  have hfy : fy = κ.hom ≫ R.map fx ≫ e := by
    have h1 : fy = Abelian.Ext.addEquiv₀ (restrictEtaleCohomologyToSchemeCharts X F 0 x) ≫ e :=
      Sheaf.H.addEquiv₀_map e (restrictEtaleCohomologyToSchemeCharts X F 0 x)
    have h2 : Abelian.Ext.addEquiv₀ (restrictEtaleCohomologyToSchemeCharts X F 0 x) =
        κ.hom ≫ R.map fx :=
      restrictEtaleCohomologyToSchemeCharts_zero_hom X F x
    exact h1.trans ((congrArg (· ≫ e) h2).trans (Category.assoc κ.hom (R.map fx) e))
  have hsy : sy ≫ G.ΓRes (op A) =
      ((sheafificationAdjunction (Et X) AddCommGrpCat.{u + 1}).homEquiv
        ((Functor.const _).obj Z) G fy).app (op A) := by
    have h := Stacks.CategoryTheory.Sheaf.constantSheafΓAdj_homEquiv_symm_app
      (J := Et X) (A := AddCommGrpCat.{u + 1}) (X := Z) (F := G) sy (op A)
    have hsymm : ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv Z G).symm sy = fy :=
      Equiv.symm_apply_apply _ _
    rw [hsymm] at h
    exact h.symm
  have hsx : sx ≫ F.ΓRes (op A.object) =
      ((sheafificationAdjunction K AddCommGrpCat.{u + 1}).homEquiv
        ((Functor.const _).obj Z) F fx).app (op A.object) := by
    have h := Stacks.CategoryTheory.Sheaf.constantSheafΓAdj_homEquiv_symm_app
      (J := K) (A := AddCommGrpCat.{u + 1}) (X := Z) (F := F) sx (op A.object)
    have hsymm : ((constantSheafΓAdj K AddCommGrpCat.{u + 1}).homEquiv Z F).symm sx = fx :=
      Equiv.symm_apply_apply _ _
    rw [hsymm] at h
    exact h.symm
  have hcompat :
      (toSheafify (Et X) ((Functor.const _).obj Z)).app (op A) ≫ κ.hom.hom.app (op A) =
        (toSheafify K ((Functor.const _).obj Z)).app (op A.object) :=
    congrArg (fun η => η.app (op A))
      (Stacks.CategoryTheory.Functor.IsDenseSubsite.toSheafify_comp_sheafEquivSheafificationCompatibility_hom_app
        (Et X) K r AddCommGrpCat.{u + 1} ((Functor.const _).obj Z))
  have hmor : sy ≫ G.ΓRes (op A) = (sx ≫ F.ΓRes (op A.object)) ≫ e.hom.app (op A) := by
    rw [hsy, hsx, hfy, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      sheafificationAdjunction_unit_app, sheafificationAdjunction_unit_app]
    change (toSheafify (Et X) ((Functor.const _).obj Z)).app (op A) ≫
        (κ.hom.hom.app (op A) ≫ (fx.hom.app (op A.object) ≫ e.hom.app (op A))) =
      ((toSheafify K ((Functor.const _).obj Z)).app (op A.object) ≫ fx.hom.app (op A.object)) ≫
        e.hom.app (op A)
    rw [← Category.assoc, hcompat]
    exact (Category.assoc _ _ _).symm
  change G.ΓRes (op A) (AddCommGrpCat.uliftZMultiplesAddEquiv _ sy) =
    e.hom.app (op A) (F.ΓRes (op A.object) (AddCommGrpCat.uliftZMultiplesAddEquiv _ sx))
  have h1 := ConcreteCategory.congr_hom hmor ⟨1⟩
  simp only [ConcreteCategory.comp_apply] at h1
  simp only [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
  exact h1

end HodgeAtoms.Stack

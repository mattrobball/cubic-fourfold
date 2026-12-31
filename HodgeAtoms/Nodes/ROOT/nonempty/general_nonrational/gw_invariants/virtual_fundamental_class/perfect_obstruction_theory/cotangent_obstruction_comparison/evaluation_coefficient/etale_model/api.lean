module

public import Mathlib.CategoryTheory.Adjunction.Unique
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.QuasiIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
/-!
# Zariski models of étale realizations
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans ChangeOfRings

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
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


/-- Restrict an isomorphism of lifted presheaves to the original Zariski opens. -/
theorem chartEtale_presheafIso (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P))) :
    let R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1
    let ε := etaleZariskiRingedToposMorphism P
    let Z := (Sheaf.moduleDirectImage ε).obj E
    let P₀ := (nativeZariskiPresheafLift P).obj N
    ∀ toPresheaf : P₀ ⟶ (SheafOfModules.forget (ringCatSheaf R) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj Z,
    IsIso toPresheaf →
    ∃ r, chartEtaleSectionModel P N E toPresheaf r := by
  intro R ε Z P₀ toPresheaf htoIso
  let e : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
  let τ := Functor.whiskerLeft e.functor.op ((PresheafOfModules.toPresheaf _).map toPresheaf)
  let m : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ⟶
      schemeEtaleZariskiModulePresheaf P E :=
    PresheafOfModules.homMk τ (fun W r x =>
      (toPresheaf.app (e.functor.op.obj W)).hom.map_smul (ULift.up r) x)
  have hi : IsIso ((PresheafOfModules.toPresheaf _).map m) := by
    change IsIso τ
    unfold τ
    infer_instance
  have hm : IsIso m := by
    refine Stacks.PresheafOfModules.isIso_of_forall_isIso_app m fun V => ?_
    exact (ConcreteCategory.isIso_iff_bijective (m.app V)).2
      (ConcreteCategory.bijective_of_isIso (((PresheafOfModules.toPresheaf _).map m).app V))
  exact ⟨asIso m, fun _ _ => rfl⟩

/-- Invertibility of the unit at an object is independent of the chosen left adjoint. -/
theorem isIso_chartUnit_of_adjunction {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) (x : C) (h : IsIso (a.unit.app x))
    (a' : F' ⊣ G) : IsIso (a'.unit.app x) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app a a']
  infer_instance

/-- The adjoint of an étale realization is invertible for a quasi-coherent module. -/
theorem isIso_chartEtaleAdjoint (P : Scheme.{u}) (M : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1) M)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    {F : _ ⥤ _} (a : F ⊣ Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P))
    (θ : F.obj M ⟶ E) (hθ : IsIso θ) :
    IsIso ((a.homEquiv M E) θ) := by
  exact Stacks.Perfect.CechAugmentation.isIso_homEquiv_of_isIso_unit_of_isIso_map
    a θ (isIso_chartUnit_of_adjunction _ M (etaleZariskiQcUnitIsIso P M hM) a)
      (Functor.map_isIso _ _)

/-- The presheaf adjoint of a lifted module isomorphism is invertible. -/
theorem isIso_chartSheafificationAdjoint (P : Scheme.{u}) (N : P.Modules) :
    ∀ (Z : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1))
      (t : (nativeZariskiModuleLift P).obj N ⟶ Z), IsIso t →
    IsIso (((PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
      ((nativeZariskiPresheafLift P).obj N) Z) t) := by
  intro Z t ht
  exact Stacks.Perfect.CechAugmentation.isIso_homEquiv_of_isIso_unit_of_isIso_map
    (PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)) t
    (nativeZariskiLift_unit_isIso P N) (Functor.map_isIso _ _)

/-- An invertible double adjoint gives the required Zariski model. -/
theorem chartEtaleModel_of_presheafIso (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (θ : (normalChartEtaleModule P).obj N ⟶ E)
    (hg : IsIso (chartEtaleAdjointMap P N E θ)) :
    ∃ r : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
        schemeEtaleZariskiModulePresheaf P E,
      isChartEtaleModuleComparison P N E r θ := by
  obtain ⟨r, hr⟩ := chartEtale_presheafIso P N E (chartEtaleAdjointMap P N E θ) hg
  exact ⟨r, hr⟩

/-- The chart comparison evaluates the double adjoint on every section. -/
theorem isChartEtaleModuleComparison_sections (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P E)
    (θ : (normalChartEtaleModule P).obj N ⟶ E) (h : isChartEtaleModuleComparison P N E r θ)
    (W : P.Opens) (x : N.val.obj (op W)) :
    (chartEtaleAdjointMap P N E θ).app (op (AsSmall.equiv.functor.obj W)) (ULift.up x) =
      r.hom.app (op W) (ULift.up x) := h W x

/-- A module on the small étale site that is the realization of a quasi-coherent scheme module
has that module as its Zariski model. -/
theorem exists_chartEtaleModel (P : Scheme.{u}) (N : P.Modules) (hN : N.IsQuasicoherent)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (θ : (normalChartEtaleModule P).obj N ≅ E) :
    ∃ r : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
        schemeEtaleZariskiModulePresheaf P E,
      isChartEtaleModuleComparison P N E r θ.hom := by
  apply chartEtaleModel_of_presheafIso P N E θ.hom
  unfold chartEtaleAdjointMap
  apply isIso_chartSheafificationAdjoint P N
  apply isIso_chartEtaleAdjoint P _ (nativeZariskiLift_qc_of_qc P N hN) E
  exact θ.isIso_hom

end HodgeAtoms.Stack

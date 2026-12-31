module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierToEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

theorem sheafOfModules_eqToHom_cast
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
    (hAB : A = B) (U : Cᵒᵖ) {T : Type (u + 1)}
    (hA : (((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj A.val).obj U : Type (u + 1)) = T)
    (hB : (B.val.obj U : Type (u + 1)) = T) (z : T) :
    ((eqToHom hAB).val.app U).hom (cast hA.symm z) = cast hB.symm z := by
  cases hAB
  have h1 : hA = hB := Subsingleton.elim _ _
  cases h1
  rfl

theorem sheafOfModules_eqToHom_symm_cast
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
    (hAB : A = B) (U : Cᵒᵖ) {T : Type (u + 1)}
    (hA : (((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj A.val).obj U : Type (u + 1)) = T)
    (hB : (B.val.obj U : Type (u + 1)) = T) (z : T) :
    ((eqToHom hAB.symm).val.app U).hom (cast hB.symm z) = cast hA.symm z := by
  cases hAB
  have h1 : hA = hB := Subsingleton.elim _ _
  cases h1
  rfl

theorem nativeZariskiModuleLift_map_eq (T : Scheme.{u}) {A B : T.Modules} (f : A ⟶ B) :
    (nativeZariskiModuleLift T).map f =
      (PresheafOfModules.sheafification (𝟙 _)).map ((nativeZariskiPresheafLift T).map f) := rfl

theorem etaleZariskiDirectImage_obj_eq_gen (T : Scheme.{u})
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj A).val.obj U : Type (u + 1)) =
      (A.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        (AsSmall.equiv.inverse.obj U.unop))) : Type (u + 1)) := rfl

theorem sheafOfModules_restrictScalars_obj_eq_gen
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}} (α : R₁ ⟶ R₂)
    (A : SheafOfModules.{u + 1} R₂) (U : Cᵒᵖ) :
    (((SheafOfModules.restrictScalars α).obj A).val.obj U : Type (u + 1)) =
      (A.val.obj U : Type (u + 1)) := rfl

theorem etaleZariskiDirectImage_map_app_cast (T : Scheme.{u})
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    (c : A ⟶ B) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (t : A.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
      (AsSmall.equiv.inverse.obj U.unop)))) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map c).val.app U).hom
        (cast (etaleZariskiDirectImage_obj_eq_gen T A U).symm t) =
      cast (etaleZariskiDirectImage_obj_eq_gen T B U).symm
        ((c.val.app (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
          (AsSmall.equiv.inverse.obj U.unop)))).hom t) :=
  Sheaf.moduleDirectImage_map_app (etaleZariskiRingedToposMorphism T) c U t

theorem sheafOfModules_restrictScalars_map_app_cast_simple
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}} (α : R₁ ⟶ R₂)
    {A B : SheafOfModules.{u + 1} R₂} (c : A ⟶ B) (U : Cᵒᵖ) (t : A.val.obj U) :
    (((SheafOfModules.restrictScalars α).map c).val.app U).hom
        (cast (sheafOfModules_restrictScalars_obj_eq_gen α A U).symm t) =
      cast (sheafOfModules_restrictScalars_obj_eq_gen α B U).symm ((c.val.app U).hom t) :=
  rfl

theorem sheafOfModules_restrictScalars_map_app_cast
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}} (α : R₁ ⟶ R₂)
    {A B : SheafOfModules.{u + 1} R₂} (c : A ⟶ B) (U : Cᵒᵖ)
    (hA : (((SheafOfModules.toSheaf R₁ ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars α).obj A)).obj.obj U : Type (u + 1)) = (A.val.obj U : Type (u + 1)))
    (hB : (((SheafOfModules.toSheaf R₁ ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars α).obj B)).obj.obj U : Type (u + 1)) = (B.val.obj U : Type (u + 1)))
    (t : A.val.obj U) :
    (((SheafOfModules.restrictScalars α).map c).val.app U).hom (cast hA.symm t) =
      cast hB.symm ((c.val.app U).hom t) := by
  have hA' : hA = rfl := Subsingleton.elim _ _
  have hB' : hB = rfl := Subsingleton.elim _ _
  subst hA' hB'
  rfl

theorem sheafOfModules_sheafifyUnit_naturality
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    {P Q : PresheafOfModules.{u + 1} R.obj} (f : P ⟶ Q) (U : Cᵒᵖ) (s : P.obj U) :
    (((PresheafOfModules.sheafification (𝟙 R.obj)).map f).val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app U s) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app Q).app U ((f.app U) s) := by
  have h := congrArg (fun k : P ⟶ (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj
        ((PresheafOfModules.sheafification (𝟙 R.obj)).obj Q).val => (k.app U) s)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.naturality f)
  exact h.symm

theorem etaleZariskiDirectImage_obj_eq_top (T : Scheme.{u})
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (V : T.Opens) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj A).val.obj
        (op (AsSmall.up.obj V)) : Type (u + 1)) =
      (A.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj V)) :
        Type (u + 1)) := rfl

theorem etaleZariskiDirectImage_map_app_cast_open (T : Scheme.{u})
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    (c : A ⟶ B) (V : T.Opens)
    (t : A.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj V))) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map c).val.app
        (op (AsSmall.up.obj V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top T A V).symm t) =
      cast (etaleZariskiDirectImage_obj_eq_top T B V).symm
        ((c.val.app (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj V))).hom t) :=
  Sheaf.moduleDirectImage_map_app (etaleZariskiRingedToposMorphism T) c (op (AsSmall.up.obj V)) t

theorem liftPullbackToEtale_unit
    (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift x.base).obj (F.pullback x).obj).obj U) :
    ((stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x).val.app U)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
            (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).obj)).unit.app
          ((nativeZariskiPresheafLift x.base).obj (F.pullback x).obj)).app U s) =
      stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y F x U s := by
  let A := PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
      (zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).obj)
  have hu := A.homEquiv_unit ((nativeZariskiPresheafLift x.base).obj (F.pullback x).obj)
    (stackFiniteLocallyFree_pullbackEtaleDirectImage Y F x)
    (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x)
  have h := hu.symm.trans (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_homEquiv Y F x)
  exact (congrArg (fun k => (k.app U) s) h).trans
    (stackFiniteLocallyFree_liftPullbackToEtalePreMap_app Y F x U s)

theorem cast_restrictScalars_symm_eq
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}} (α : R₁ ⟶ R₂)
    (A : SheafOfModules.{u + 1} R₂) (U : Cᵒᵖ) (t : A.val.obj U) :
    (t : ((SheafOfModules.restrictScalars α).obj A).val.obj U) =
      cast (sheafOfModules_restrictScalars_obj_eq_gen α A U).symm t := rfl


end CarrierToEtale

end HodgeAtoms.Stack

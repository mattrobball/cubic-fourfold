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
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Direct-image/eqToHom compatibility for plain sheaves: the composite of the two
`eqToHom` transports with the étale-to-Zariski direct image of a restricted morphism,
applied to a section identified by `hw` with a cast of `z`, is the cast of the morphism
applied to `z`. This is the `hDirComp`/`hRHS` computation of
`etaleMap_carrierMap_liftPullbackToEtale`, stated over plain sheaves so that the concrete
stack terms enter only as arguments. -/
theorem sheafOfModules_directImage_eqToHom_comp_cast (T : Scheme.{u})
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)}
    {A1 B1 : SheafOfModules.{u + 1} (structureSheaf (schemeStack T).toSchPseudofunctor)}
    (c : A1 ⟶ B1)
    (hA : A = (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj A1))
    (hB : B = (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj B1))
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (hAobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj A.val).obj U : Type (u + 1)) =
      (A1.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        (AsSmall.equiv.inverse.obj U.unop))) : Type (u + 1)))
    (hBobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj B.val).obj U : Type (u + 1)) =
      (B1.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        (AsSmall.equiv.inverse.obj U.unop))) : Type (u + 1)))
    (w : (((PresheafOfModules.restrictScalars (𝟙 _)).obj A.val).obj U))
    (z : A1.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
      (AsSmall.equiv.inverse.obj U.unop))))
    (hw : w = cast hAobj.symm z) :
    ((eqToHom hA ≫ (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map
        ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).map c) ≫
      eqToHom hB.symm).val.app U).hom w =
      cast hBobj.symm ((c.val.app (op ((zariskiRestrictionSiteFunctor
        (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        (AsSmall.equiv.inverse.obj U.unop)))).hom z) := by
  subst hw
  let Dm := (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).map c)
  let hDA := etaleZariskiDirectImage_obj_eq_gen T
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj A1) U
  let hDB := etaleZariskiDirectImage_obj_eq_gen T
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj B1) U
  let hRA := sheafOfModules_restrictScalars_obj_eq_gen
    (structureSheafComparison (schemeStack T)).hom A1
    (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
      (AsSmall.equiv.inverse.obj U.unop)))
  let hRB := sheafOfModules_restrictScalars_obj_eq_gen
    (structureSheafComparison (schemeStack T)).hom B1
    (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
      (AsSmall.equiv.inverse.obj U.unop)))
  have hcomp : ((eqToHom hA ≫ Dm ≫ eqToHom hB.symm).val.app U).hom (cast hAobj.symm z) =
      ((eqToHom hB.symm).val.app U).hom
        ((Dm.val.app U).hom (cast (hDA.trans hRA).symm z)) := by
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      SheafOfModules.comp_val, PresheafOfModules.comp_app]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg (fun w => ((eqToHom hB.symm).val.app U).hom ((Dm.val.app U).hom w))
      (sheafOfModules_eqToHom_cast hA U hAobj (hDA.trans hRA) z)
  have hcast_split : cast (hDA.trans hRA).symm z = cast hDA.symm (cast hRA.symm z) := by
    rw [cast_cast]
  have hcast_splitB : cast hDB.symm (cast hRB.symm ((c.val.app (op
        ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
          (AsSmall.equiv.inverse.obj U.unop)))).hom z)) =
      cast (hDB.trans hRB).symm ((c.val.app (op
        ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
          (AsSmall.equiv.inverse.obj U.unop)))).hom z) := by
    rw [cast_cast]
  calc ((eqToHom hA ≫ Dm ≫ eqToHom hB.symm).val.app U).hom (cast hAobj.symm z)
      = ((eqToHom hB.symm).val.app U).hom
          ((Dm.val.app U).hom (cast (hDA.trans hRA).symm z)) := hcomp
    _ = ((eqToHom hB.symm).val.app U).hom
          ((Dm.val.app U).hom (cast hDA.symm (cast hRA.symm z))) :=
        congrArg (fun w => ((eqToHom hB.symm).val.app U).hom ((Dm.val.app U).hom w)) hcast_split
    _ = ((eqToHom hB.symm).val.app U).hom
          (cast hDB.symm
            ((((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).map
              c).val.app (op ((zariskiRestrictionSiteFunctor
                (schemeStack T).toSchPseudofunctor T
                ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
                ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
                (AsSmall.equiv.inverse.obj U.unop)))).hom (cast hRA.symm z))) :=
        congrArg (fun w => ((eqToHom hB.symm).val.app U).hom w)
          (etaleZariskiDirectImage_map_app_cast T ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).map c) U _)
    _ = ((eqToHom hB.symm).val.app U).hom
          (cast hDB.symm (cast hRB.symm ((c.val.app (op
            ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
              ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
              ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
              (AsSmall.equiv.inverse.obj U.unop)))).hom z))) :=
        congrArg (fun w => ((eqToHom hB.symm).val.app U).hom (cast hDB.symm w))
          (sheafOfModules_restrictScalars_map_app_cast_simple (structureSheafComparison (schemeStack T)).hom c _ z)
    _ = ((eqToHom hB.symm).val.app U).hom
          (cast (hDB.trans hRB).symm ((c.val.app (op
            ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
              ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
              ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
              (AsSmall.equiv.inverse.obj U.unop)))).hom z)) :=
        congrArg (fun w => ((eqToHom hB.symm).val.app U).hom w) hcast_splitB
    _ = (cast hBobj.symm ((c.val.app (op ((zariskiRestrictionSiteFunctor
          (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
          (AsSmall.equiv.inverse.obj U.unop)))).hom z) : B.val.obj U) :=
        sheafOfModules_eqToHom_symm_cast hB U hBobj (hDB.trans hRB)
          ((c.val.app (op ((zariskiRestrictionSiteFunctor
            (schemeStack T).toSchPseudofunctor T
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
            (AsSmall.equiv.inverse.obj U.unop)))).hom z)

/-- The `hRHS` computation of `etaleMap_carrierMap_liftPullbackToEtale`, with the
concrete stack data (Φ, g, pullbacks, chart, G, V, sM) abstracted as variables related
to the concrete terms by hypotheses, so that the application of
`sheafOfModules_directImage_eqToHom_comp_cast` checks syntactically after substitution. -/
theorem etaleMap_carrierMap_liftPullbackToEtale_aux {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (M.pullback x).obj).obj U)
    (Φ : M.carrier ⟶ N.carrier) (_hΦ : Φ = etaleMap_carrierMap Y hY M N hM hN φ)
    (G : x.base.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack x.base).toSchPseudofunctor)
    (hG : G = zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale)
    (V : x.base.Opens) (hV : V = AsSmall.equiv.inverse.obj U.unop)
    (sM : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M).carrier (G.obj V)))
    (hAobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj
        (stackFiniteLocallyFree_pullbackEtaleDirectImage Y M x).val).obj U : Type (u + 1)) =
      ((stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M)).val.obj (op (G.obj V)) : Type (u + 1)))
    (hBobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj
        (stackFiniteLocallyFree_pullbackEtaleDirectImage Y N x).val).obj U : Type (u + 1)) =
      ((stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)).val.obj (op (G.obj V)) : Type (u + 1)))
    (hw : stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y M x U s =
      cast hAobj.symm (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M) (op (G.obj V)) sM)) :
    ((eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
          ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).map
            (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ))) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm).val.app U).hom
        (stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y M x U s) =
      cast hBobj.symm
        (((stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ)).val.app
          (op (G.obj V))).hom
          (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M) (op (G.obj V)) sM)) := by
  subst hG
  subst hV
  exact @sheafOfModules_directImage_eqToHom_comp_cast x.base
    (stackFiniteLocallyFree_pullbackEtaleDirectImage Y M x)
    (stackFiniteLocallyFree_pullbackEtaleDirectImage Y N x)
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M))
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N))
    (stackFiniteLocallyFree_toEtaleMap
      (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ))
    (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x)
    (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x) U
    hAobj hBobj
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y M x U s)
    (stackFiniteLocallyFree_toEtaleSection
      (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M)
      (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
        ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
        ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj
        (AsSmall.equiv.inverse.obj U.unop))) sM)
    hw

/-- Final assembly of `etaleMap_carrierMap_liftPullbackToEtale` over variable morphisms:
the composite `(f ≫ gN)` and `(gM ≫ e1 ≫ hD ≫ e2)` applied to the sheafification unit
section agree, given the unit naturality, the two lift-unit identifications, the two
pointwise computations `hLHS`/`hRHS`, and the section compatibility `hsec`, all as
hypotheses over plain sheaves. -/
theorem etaleMap_carrierMap_liftPullbackToEtale_final (T : Scheme.{u})
    {P Q : PresheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj}
    {C1 C2 D1 D2 : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)}
    (f : (PresheafOfModules.sheafification (𝟙 _)).obj P ⟶
      (PresheafOfModules.sheafification (𝟙 _)).obj Q) (pf : P ⟶ Q)
    (gM : (PresheafOfModules.sheafification (𝟙 _)).obj P ⟶ C1)
    (gN : (PresheafOfModules.sheafification (𝟙 _)).obj Q ⟶ C2)
    (e1 : C1 ⟶ D1) (hD : D1 ⟶ D2) (e2 : D2 ⟶ C2)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (s : P.obj U)
    (wM : C1.val.obj U) (wN : C2.val.obj U)
    {A1 B1 : SheafOfModules.{u + 1} (structureSheaf (schemeStack T).toSchPseudofunctor)}
    (cmap : A1 ⟶ B1)
    (U' : (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)ᵒᵖ)
    (zM : A1.val.obj U') (zN : B1.val.obj U')
    (hBobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj C2.val).obj U : Type (u + 1)) =
      (B1.val.obj U' : Type (u + 1)))
    (hnat : ((f.val.app U) (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s)) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app Q).app U ((pf.app U) s)))
    (hunitN : ((gN.val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app Q).app U ((pf.app U) s))) = wN)
    (hunitM : ((gM.val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s)) = wM)
    (hLHS : wN = cast hBobj.symm zN)
    (hRHS : (((e1 ≫ hD ≫ e2).val.app U) wM) =
      cast hBobj.symm ((cmap.val.app U') zM))
    (hsec : ((cmap.val.app U') zM) = zN) :
    (((f ≫ gN).val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s)) =
      (((gM ≫ e1 ≫ hD ≫ e2).val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s)) := by
  calc (((f ≫ gN).val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s))
      = ((gN.val.app U) ((f.val.app U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s))) := rfl
    _ = ((gN.val.app U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app Q).app U
            ((pf.app U) s))) :=
        congrArg (fun w => (gN.val.app U) w) hnat
    _ = wN := hunitN
    _ = (cast hBobj.symm zN : C2.val.obj U) := hLHS
    _ = (cast hBobj.symm ((cmap.val.app U') zM) : C2.val.obj U) :=
        congrArg (fun w => cast hBobj.symm w) hsec.symm
    _ = (((e1 ≫ hD ≫ e2).val.app U) wM) := hRHS.symm
    _ = (((gM ≫ e1 ≫ hD ≫ e2).val.app U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app P).app U s)) :=
        congrArg (fun w => ((e1 ≫ hD ≫ e2).val.app U) w) hunitM.symm

/-- Pointwise form of `etaleMap_carrierMap_liftPullbackToEtale` with Φ, ψx, V, sM, sN
abstracted as variables (G and the projection point inlined), proved from
`etaleMap_carrierMap_liftPullbackToEtale_aux` and
`etaleMap_carrierMap_liftPullbackToEtale_final`. -/
theorem etaleMap_carrierMap_liftPullbackToEtale_pointwise_aux {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (M.pullback x).obj).obj U)
    (Φ : M.carrier ⟶ N.carrier) (_hΦ : Φ = etaleMap_carrierMap Y hY M N hM hN φ)
    (ψx : (M.pullback x).obj ⟶ (N.pullback x).obj)
    (_hψx : ψx = etaleMap_schemeMap Y hY M N hM hN φ x)
    (sM : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M).carrier ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))))
    (hsM : sM = ⟨fun j =>
      let h_j : j.1.unop ⟶ x.base :=
        pt (yoneda.obj x.base) (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j).fiber
      let a_j : (Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
            (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j) ⟶ x :=
        Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
      (M.pullbackIso x).inv.app (op (Over.mk a_j))
        (h_j.pullbackSectionsLE (M.pullback x).obj (AsSmall.equiv.inverse.obj U.unop) ⊤
          (zariskiRestriction_elem_preimage_top x.base (AsSmall.equiv.inverse.obj U.unop) j) s.down),
      fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y M x U s a⟩)
    (sN : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N).carrier ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))))
    (hsN : sN = ⟨fun j =>
      let h_j : j.1.unop ⟶ x.base :=
        pt (yoneda.obj x.base) (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j).fiber
      let a_j : (Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
            (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j) ⟶ x :=
        Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
      (N.pullbackIso x).inv.app (op (Over.mk a_j))
        (h_j.pullbackSectionsLE (N.pullback x).obj (AsSmall.equiv.inverse.obj U.unop) ⊤
          (zariskiRestriction_elem_preimage_top x.base (AsSmall.equiv.inverse.obj U.unop) j)
          ((((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx).app U s).down)),
      fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y N x U _ a⟩)
    (hAobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj
        (stackFiniteLocallyFree_pullbackEtaleDirectImage Y M x).val).obj U : Type (u + 1)) =
      ((stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M)).val.obj
        (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) : Type (u + 1)))
    (hBobj : (((PresheafOfModules.restrictScalars (𝟙 _)).obj
        (stackFiniteLocallyFree_pullbackEtaleDirectImage Y N x).val).obj U : Type (u + 1)) =
      ((stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)).val.obj
        (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) : Type (u + 1)))
    (hwM : stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y M x U s =
      cast hAobj.symm (stackFiniteLocallyFree_toEtaleSection
        (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M) (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sM))
    (hwN : stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y N x U
        (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx).app U s) =
      cast hBobj.symm (stackFiniteLocallyFree_toEtaleSection
        (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N) (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sN)) :
    (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map ψx ≫
        stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y N x).val.app U)
        ((((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
            (M.pullback x).obj)).app U) s) =
      (((stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x) ≫
          (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
            ((SheafOfModules.restrictScalars
                (structureSheafComparison (schemeStack x.base)).hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ))) ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm).val.app U)
        ((((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
            (M.pullback x).obj)).app U) s)) := by
  have hRHS := @etaleMap_carrierMap_liftPullbackToEtale_aux _ Y hY M N rM rN hM hN φ x U s Φ _hΦ
    (zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale) rfl (AsSmall.equiv.inverse.obj U.unop) rfl sM hAobj hBobj hwM
  have hsec : ((stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ)).val.app
        (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))))
        (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M)
          (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sM) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)
        (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sN := by
    subst _hΦ
    subst _hψx
    subst hsM
    subst hsN
    apply stackFiniteLocallyFree_toEtaleMap_section
    intro j
    rw [stackFiniteLocallyFree_pullbackMap_val]
    let h_j : j.1.unop ⟶ x.base :=
      pt (yoneda.obj x.base) (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j).fiber
    let a_j : (Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
          (etaleElemToCoGroth ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)) j) ⟶ x :=
      Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
    exact (etaleMap_carrierMap_pullbackIso Y hY M N hM hN φ a_j
      (h_j.pullbackSectionsLE (M.pullback x).obj (AsSmall.equiv.inverse.obj U.unop) ⊤
        (zariskiRestriction_elem_preimage_top x.base (AsSmall.equiv.inverse.obj U.unop) j) s.down)).trans
      (congrArg ((N.pullbackIso x).inv.app (op (Over.mk a_j)))
        (Scheme.Hom.pullbackSectionsLE_naturality h_j (M.pullback x).obj (AsSmall.equiv.inverse.obj U.unop) ⊤
          (zariskiRestriction_elem_preimage_top x.base (AsSmall.equiv.inverse.obj U.unop) j) (etaleMap_schemeMap Y hY M N hM hN φ x) s.down))
  have hnat : (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map ψx).val.app U)
        ((((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
            (M.pullback x).obj)).app U) s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
        ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
          (N.pullback x).obj)).app U)
        ((((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx).app U) s) :=
    sheafOfModules_sheafifyUnit_naturality _ U s
  exact @etaleMap_carrierMap_liftPullbackToEtale_final x.base
    ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (M.pullback x).obj)
    ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (N.pullback x).obj)
    (stackFiniteLocallyFree_pullbackEtaleDirectImage Y M x)
    (stackFiniteLocallyFree_pullbackEtaleDirectImage Y N x)
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M))))
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N))))
    ((PresheafOfModules.sheafification (𝟙 _)).map
      ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx))
    ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx)
    (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x)
    (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y N x)
    (eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x))
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ))))
    (eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm)
    U s
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y M x U s)
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y N x U
      (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx).app U s))
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M))
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N))
    (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) Φ))
    (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop)))
    (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M)
      (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sM)
    (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)
      (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj (AsSmall.equiv.inverse.obj U.unop))) sN)
    hBobj hnat
    (liftPullbackToEtale_unit Y N x U
      (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map ψx).app U s))
    (liftPullbackToEtale_unit Y M x U s)
    hwN hRHS hsec

end HodgeAtoms.Stack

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
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift_gen

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

-- (no local uliftCategory instance: it made statement elaboration whnf-timeout)

section CarrierToEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

/-- Pointwise form of `etaleMap_carrierMap_liftPullbackToEtale` at a test object
`x`, an open `U` and a section `s`, proved by
`etaleMap_carrierMap_liftPullbackToEtale_pointwise_aux`. -/
theorem etaleMap_carrierMap_liftPullbackToEtale_pointwise
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (M.pullback x).obj).obj U) :
    (((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
        (etaleMap_schemeMap Y hY M N hM hN φ x) ≫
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
                (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x)
                  (etaleMap_carrierMap Y hY M N hM hN φ)))) ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm).val.app U)
        ((((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
          ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
            (M.pullback x).obj)).app U) s)) := by
  let Φ := etaleMap_carrierMap Y hY M N hM hN φ
  let ψx := etaleMap_schemeMap Y hY M N hM hN φ x
  let T := x.base
  let g := projectiveBundlePoint x
  let M_T := stackFiniteLocallyFree_pullback g M
  let N_T := stackFiniteLocallyFree_pullback g N
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
  let V : T.Opens := AsSmall.equiv.inverse.obj U.unop
  let sM : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M_T.carrier (G.obj V)) :=
    ⟨fun j =>
      let h_j : j.1.unop ⟶ T := pt (yoneda.obj T) (etaleElemToCoGroth (G.obj V) j).fiber
      let a_j : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth (G.obj V) j) ⟶ x :=
        Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
      (M.pullbackIso x).inv.app (op (Over.mk a_j))
        (h_j.pullbackSectionsLE (M.pullback x).obj V ⊤
          (zariskiRestriction_elem_preimage_top T V j) s.down),
      fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y M x U s a⟩
  let sN : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N_T.carrier (G.obj V)) :=
    ⟨fun j =>
      let h_j : j.1.unop ⟶ T := pt (yoneda.obj T) (etaleElemToCoGroth (G.obj V) j).fiber
      let a_j : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth (G.obj V) j) ⟶ x :=
        Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
      (N.pullbackIso x).inv.app (op (Over.mk a_j))
        (h_j.pullbackSectionsLE (N.pullback x).obj V ⊤
          (zariskiRestriction_elem_preimage_top T V j)
          ((((nativeZariskiPresheafLift T).map ψx).app U s).down)),
      fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y N x U _ a⟩
  exact etaleMap_carrierMap_liftPullbackToEtale_pointwise_aux Y hY M N hM hN φ x U s
    Φ rfl ψx rfl sM rfl sN rfl
    (etaleZariskiDirectImage_obj_eq Y M x U)
    (etaleZariskiDirectImage_obj_eq Y N x U)
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun_eq Y M x U s)
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun_eq Y N x U
      (((nativeZariskiPresheafLift T).map ψx).app U s))

/-- Compatibility of `etaleMap_schemeMap` and `etaleMap_carrierMap` with
`stackFiniteLocallyFree_liftPullbackToEtaleDirectImage`. -/
theorem etaleMap_carrierMap_liftPullbackToEtale
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (nativeZariskiModuleLift x.base).map (etaleMap_schemeMap Y hY M N hM hN φ x) ≫
        stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y N x =
      stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x) ≫
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
          ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x)
                (etaleMap_carrierMap Y hY M N hM hN φ)))) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm := by
  let Φ := etaleMap_carrierMap Y hY M N hM hN φ
  let ψx := etaleMap_schemeMap Y hY M N hM hN φ x
  let T := x.base
  let g := projectiveBundlePoint x
  let M_T := stackFiniteLocallyFree_pullback g M
  let N_T := stackFiniteLocallyFree_pullback g N
  let hDirRaw := (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g Φ)))
  with_reducible change (nativeZariskiModuleLift T).map ψx ≫
      stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y N x =
    stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x ≫ eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y M x) ≫ hDirRaw ≫ eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm
  apply Stacks.PresheafOfModules.sheafification_hom_ext_apply
  intro U s
  exact etaleMap_carrierMap_liftPullbackToEtale_pointwise Y hY M N hM hN φ x U s

end CarrierToEtale

end HodgeAtoms.Stack

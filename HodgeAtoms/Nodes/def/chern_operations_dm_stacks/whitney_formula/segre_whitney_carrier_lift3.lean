module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_test_lift
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierLift

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

set_option backward.isDefEq.respectTransparency false in
theorem etaleMap_carrierMap_id
    (M : StackFiniteLocallyFreeModule Y.X) {rM : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM) :
    etaleMap_carrierMap Y hY M M hM hM (𝟙 (stackFiniteLocallyFree_toEtale M)) = 𝟙 M.carrier := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [etaleMap_carrierMap_val_app, etaleMap_carrierMap_app_eq]
  simp only [CategoryTheory.ConcreteCategory.comp_apply]
  have hsch : etaleMap_schemeMap Y hY M M hM hM (𝟙 _) x.unop = 𝟙 _ := by
    rw [etaleMap_schemeMap_eq]
    rw [etaleMap_testModuleMap_id, Category.id_comp]
    exact congrArg (fun k => k.hom)
      ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose x.unop).inv_hom_id
  rw [hsch, CategoryTheory.Functor.map_id]
  exact congrArg (fun k => k.app (op (Over.mk (𝟙 x.unop))) z) (M.pullbackIso x.unop).hom_inv_id

private theorem etaleMap_schemeMap_comp
    (M N P : StackFiniteLocallyFreeModule Y.X) {rM rN rP : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (hP : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = rP)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (ψ : stackFiniteLocallyFree_toEtale N ⟶ stackFiniteLocallyFree_toEtale P)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    etaleMap_schemeMap Y hY M P hM hP (φ ≫ ψ) x =
      etaleMap_schemeMap Y hY M N hM hN φ x ≫
        etaleMap_schemeMap Y hY N P hN hP ψ x := by
  have : (nativeZariskiModuleLift x.base).Faithful :=
    (nativeZariskiModuleLift_full_and_faithful x.base).2
  apply (nativeZariskiModuleLift x.base).map_injective
  have hMiso : IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x) := by
    let ψM := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose x
    have hψM := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose_spec.1 x
    have hEq : stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x =
        (projectiveBundleTestModule_liftIso hY _
          (stackFiniteLocallyFree_toEtale_hasRank hY M rM hM) (projectiveBundlePoint x)).inv ≫
          (nativeZariskiModuleLift x.base).map ψM.hom.hom := by
      rw [hψM, Iso.inv_hom_id_assoc]
    rw [hEq]
    have : IsIso ψM.hom.hom := ⟨ψM.inv.hom, congrArg (fun k => k.hom) ψM.hom_inv_id,
      congrArg (fun k => k.hom) ψM.inv_hom_id⟩
    infer_instance
  apply (cancel_epi (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x)).1
  rw [etaleMap_schemeMap_lift, CategoryTheory.Functor.map_comp, ← Category.assoc,
    etaleMap_schemeMap_lift, Category.assoc, etaleMap_schemeMap_lift,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, etaleMap_testEtaleMap_comp]

set_option backward.isDefEq.respectTransparency false in
theorem etaleMap_carrierMap_comp
    (M N P : StackFiniteLocallyFreeModule Y.X) {rM rN rP : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (hP : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = rP)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (ψ : stackFiniteLocallyFree_toEtale N ⟶ stackFiniteLocallyFree_toEtale P) :
    etaleMap_carrierMap Y hY M P hM hP (φ ≫ ψ) =
      etaleMap_carrierMap Y hY M N hM hN φ ≫ etaleMap_carrierMap Y hY N P hN hP ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hNiso : ∀ w,
      ((N.pullbackIso x.unop).hom.app (op (Over.mk (𝟙 x.unop))))
        (((N.pullbackIso x.unop).inv.app (op (Over.mk (𝟙 x.unop)))) w) = w :=
    fun w => congrArg (fun k => k.app (op (Over.mk (𝟙 x.unop))) w) (N.pullbackIso x.unop).inv_hom_id
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app]
  rw [etaleMap_carrierMap_val_app Y hY M P hM hP (φ ≫ ψ) x.unop,
    etaleMap_carrierMap_val_app Y hY N P hN hP ψ x.unop,
    etaleMap_carrierMap_val_app Y hY M N hM hN φ x.unop]
  simp only [etaleMap_carrierMap_app_eq]
  simp only [CategoryTheory.ConcreteCategory.comp_apply]
  rw [etaleMap_schemeMap_comp Y hY M N P hM hN hP φ ψ x.unop,
    CategoryTheory.Functor.map_comp]
  exact congrArg ((P.pullbackIso x.unop).inv.app (op (Over.mk (𝟙 x.unop))))
    (congrArg (⇑(((Scheme.Modules.pullback (𝟙 x.unop.base)).map
        (etaleMap_schemeMap Y hY N P hN hP ψ x.unop)).val.app (op ⊤)))
      (hNiso ((((Scheme.Modules.pullback (𝟙 x.unop.base)).map
        (etaleMap_schemeMap Y hY M N hM hN φ x.unop)).val.app (op ⊤))
          (((M.pullbackIso x.unop).hom.app (op (Over.mk (𝟙 x.unop)))) z))).symm)

/-- An isomorphism on the small étale site lifts to an isomorphism of carriers on the big site. -/
def etaleIso_carrierIso
    (M N : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = r)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r)
    (e : stackFiniteLocallyFree_toEtale M ≅ stackFiniteLocallyFree_toEtale N) :
    M.carrier ≅ N.carrier where
  hom := etaleMap_carrierMap Y hY M N hM hN e.hom
  inv := etaleMap_carrierMap Y hY N M hN hM e.inv
  hom_inv_id := by
    rw [← etaleMap_carrierMap_comp, e.hom_inv_id, etaleMap_carrierMap_id]
  inv_hom_id := by
    rw [← etaleMap_carrierMap_comp, e.inv_hom_id, etaleMap_carrierMap_id]

end CarrierLift

end HodgeAtoms.Stack

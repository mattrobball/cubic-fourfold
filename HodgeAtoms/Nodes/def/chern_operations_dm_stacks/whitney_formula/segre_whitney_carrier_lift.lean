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

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierLift

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

/-- The scheme-level pullback morphism induced by a small étale morphism between Cartesian
finite locally free modules of constant ranks. -/
def etaleMap_schemeMap
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (M.pullback x).obj ⟶ (N.pullback x).obj :=
  ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose x).inv.hom ≫
    (etaleMap_testModuleMap_exists hY
      (stackFiniteLocallyFree_toEtale_hasRank hY M rM hM)
      (stackFiniteLocallyFree_toEtale_hasRank hY N rN hN)
      φ (projectiveBundlePoint x)).choose ≫
    ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose x).hom.hom

theorem etaleMap_schemeMap_lift
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x ≫
        (nativeZariskiModuleLift x.base).map (etaleMap_schemeMap Y hY M N hM hN φ x) =
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
          (etaleMap_testEtaleMap hY φ (projectiveBundlePoint x)) ≫
        stackProjectiveBundle_etalePullbackToLiftPullback Y hY N x := by
  let ψM := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose x
  let ψN := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose x
  let hM_et := stackFiniteLocallyFree_toEtale_hasRank hY M rM hM
  let hN_et := stackFiniteLocallyFree_toEtale_hasRank hY N rN hN
  have hψM : (nativeZariskiModuleLift x.base).map ψM.hom.hom =
      (projectiveBundleTestModule_liftIso hY _ hM_et (projectiveBundlePoint x)).hom ≫
        stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x :=
    (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose_spec.1 x
  have hψN : (nativeZariskiModuleLift x.base).map ψN.hom.hom =
      (projectiveBundleTestModule_liftIso hY _ hN_et (projectiveBundlePoint x)).hom ≫
        stackProjectiveBundle_etalePullbackToLiftPullback Y hY N x :=
    (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose_spec.1 x
  have hψM_inv : stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x ≫
      (nativeZariskiModuleLift x.base).map ψM.inv.hom =
      (projectiveBundleTestModule_liftIso hY _ hM_et (projectiveBundlePoint x)).inv := by
    have h1 : (projectiveBundleTestModule_liftIso hY _ hM_et (projectiveBundlePoint x)).inv ≫
        (nativeZariskiModuleLift x.base).map ψM.hom.hom =
        stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x := by
      rw [hψM, Iso.inv_hom_id_assoc]
    rw [← h1, Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hcomp : ψM.hom.hom ≫ ψM.inv.hom = 𝟙 _ :=
      congrArg (fun k => k.hom) ψM.hom_inv_id
    rw [hcomp, CategoryTheory.Functor.map_id, Category.comp_id]
  dsimp only [etaleMap_schemeMap]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← Category.assoc, hψM_inv,
    (etaleMap_testModuleMap_exists hY hM_et hN_et φ (projectiveBundlePoint x)).choose_spec, hψN]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem etaleMap_schemeMap_trans
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (stackFiniteLocallyFree_trans M a).hom.hom ≫
        etaleMap_schemeMap Y hY M N hM hN φ x' =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (M.pullback x)) ≫
        (Scheme.Modules.pullback a.base).map (etaleMap_schemeMap Y hY M N hM hN φ x) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (N.pullback x)).symm ≫
        (stackFiniteLocallyFree_trans N a).hom.hom := by
  let ψM := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose
  let ψN := (stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose
  let hM_et := stackFiniteLocallyFree_toEtale_hasRank hY M rM hM
  let hN_et := stackFiniteLocallyFree_toEtale_hasRank hY N rN hN
  have htrM : ((FiniteLocallyFreeSheaf.pullback a.base).map (ψM x).inv).hom ≫
      (stackProjNativeComparison Y.X hY _ hM_et a).hom.hom ≫ (ψM x').hom.hom =
      (stackFiniteLocallyFree_trans M a).hom.hom := by
    have h := congrArg (fun e => ((FiniteLocallyFreeSheaf.pullback a.base).map (ψM x).inv ≫ e.hom).hom)
      ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose_spec.2 a)
    simpa [Category.assoc, ← CategoryTheory.Functor.map_comp] using h
  have htrN : (stackProjNativeComparison Y.X hY _ hN_et a).hom.hom ≫ (ψN x').hom.hom =
      ((FiniteLocallyFreeSheaf.pullback a.base).map (ψN x).hom).hom ≫
        (stackFiniteLocallyFree_trans N a).hom.hom :=
    congrArg (fun e => e.hom.hom)
      ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose_spec.2 a)
  have hψM_id : (ψM x').hom.hom ≫ (ψM x').inv.hom = 𝟙 _ :=
    congrArg (fun k => k.hom) (ψM x').hom_inv_id
  rw [← htrM]
  dsimp only [etaleMap_schemeMap]
  simp only [Category.assoc]
  rw [← Category.assoc ((ψM x').hom.hom), hψM_id, Category.id_comp]
  rw [FiniteLocallyFreeSheaf.pullback_map_hom, stackProjNativeComparison_hom_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (projectiveBundleNativeComparison hY _ hM_et a).hom,
    etaleMap_testModuleMap_nat hY hM_et hN_et φ a, Category.assoc]
  rw [show (projectiveBundleNativeComparison hY _ hN_et a).hom ≫ (ψN x').hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base _).symm ≫
        (stackProjNativeComparison Y.X hY _ hN_et a).hom.hom ≫ (ψN x').hom.hom by
    rw [stackProjNativeComparison_hom_hom]; simp]
  rw [htrN, FiniteLocallyFreeSheaf.pullback_map_hom]
  dsimp only [ψM, ψN, hM_et, hN_et]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

def etaleMap_carrierMap_app
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    M.carrier.val.obj (op x) ⟶ N.carrier.val.obj (op x) :=
  (M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
    ((Scheme.Modules.pullback (𝟙 x.base)).map
      (etaleMap_schemeMap Y hY M N hM hN φ x)).val.app (op ⊤) ≫
    (N.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))

set_option backward.isDefEq.respectTransparency false in
theorem etaleMap_carrierMap_app_pullbackIso
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    {y0 x0 : Y.X.toSchPseudofunctor.CoGrothendieck} (f : y0 ⟶ x0)
    (z : ((Scheme.Modules.pullback f.base).obj (M.pullback x0).obj).val.obj (op ⊤)) :
    (etaleMap_carrierMap_app Y hY M N hM hN φ y0)
        ((M.pullbackIso x0).inv.app (op (Over.mk f)) z) =
      (N.pullbackIso x0).inv.app (op (Over.mk f))
        ((((Scheme.Modules.pullback f.base).map
          (etaleMap_schemeMap Y hY M N hM hN φ x0)).val.app (op ⊤)) z) := by
  let ψx := etaleMap_schemeMap Y hY M N hM hN φ x0
  let ψy := etaleMap_schemeMap Y hY M N hM hN φ y0
  let z1 := ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback x0)).symm).val.app (op ⊤)) z
  have htopM := congrArg (fun k => k z1) (stackFiniteLocallyFree_transApp_top_slice M f)
  have htopN := fun w => congrArg (fun k => k w) (stackFiniteLocallyFree_transApp_top_slice N f)
  have hsq := congrArg (fun k => (k.val.app (op ⊤)) z1)
    (etaleMap_schemeMap_trans Y hY M N hM hN φ f)
  have hcancelM : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback x0))).val.app (op ⊤) z1 = z :=
    congrArg (fun k => (k.val.app (op ⊤)) z)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback x0))).inv_hom_id
  have hcancelN : ∀ w,
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0))).val.app (op ⊤)
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0)).symm).val.app (op ⊤) w) = w :=
    fun w => congrArg (fun k => (k.val.app (op ⊤)) w)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0))).inv_hom_id
  have hpidN : ∀ w,
      ((Scheme.Modules.pullbackId y0.base).inv.app (N.pullback y0).obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId y0.base).hom.app (N.pullback y0).obj).val.app (op ⊤) w) = w :=
    fun w => congrArg (fun k => (k.val.app (op ⊤)) w)
      ((Scheme.Modules.pullbackId y0.base).app (N.pullback y0).obj).hom_inv_id
  have hNiso : ∀ w,
      (N.pullbackIso y0).inv.app (op (Over.mk (𝟙 y0)))
        ((N.pullbackIso y0).hom.app (op (Over.mk (𝟙 y0))) w) = w :=
    fun w => congrArg (fun k => k.app (op (Over.mk (𝟙 y0))) w) (N.pullbackIso y0).hom_inv_id
  have hidy : ∀ w,
      ψy.val.app (op ⊤)
        (((Scheme.Modules.pullbackId y0.base).hom.app (M.pullback y0).obj).val.app (op ⊤) w) =
      ((Scheme.Modules.pullbackId y0.base).hom.app (N.pullback y0).obj).val.app (op ⊤)
        ((((Scheme.Modules.pullback (𝟙 y0.base)).map ψy).val.app (op ⊤)) w) :=
    fun w => (congrArg (fun k => (k.val.app (op ⊤)) w)
      ((Scheme.Modules.pullbackId y0.base).hom.naturality ψy)).symm
  have h1 := congrArg (fun t =>
    (N.pullbackIso y0).inv.app (op (Over.mk (𝟙 y0)))
      (((Scheme.Modules.pullbackId y0.base).inv.app (N.pullback y0).obj).val.app (op ⊤) t)) hsq
  change (N.pullbackIso y0).inv.app (op (Over.mk (𝟙 y0)))
      (((Scheme.Modules.pullbackId y0.base).inv.app (N.pullback y0).obj).val.app (op ⊤)
        (ψy.val.app (op ⊤) ((stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤) z1))) =
    (N.pullbackIso y0).inv.app (op (Over.mk (𝟙 y0)))
      (((Scheme.Modules.pullbackId y0.base).inv.app (N.pullback y0).obj).val.app (op ⊤)
        ((stackFiniteLocallyFree_trans N f).hom.hom.val.app (op ⊤)
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0)).symm).val.app (op ⊤)
            ((((Scheme.Modules.pullback f.base).map ψx).val.app (op ⊤))
              ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback x0))).val.app (op ⊤) z1))))) at h1
  change (stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤) z1 =
    ((Scheme.Modules.pullbackId y0.base).hom.app (M.pullback y0).obj).val.app (op ⊤)
      ((M.pullbackIso y0).hom.app (op (Over.mk (𝟙 y0)))
        ((M.pullbackIso x0).inv.app (op (Over.mk f))
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback x0))).val.app (op ⊤) z1))) at htopM
  rw [htopM, hidy, hpidN, hcancelM] at h1
  let wN := (((Scheme.Modules.pullback f.base).map ψx).val.app (op ⊤)) z
  let wN1 := (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0)).symm).val.app (op ⊤) wN
  have htopN' := htopN wN1
  change (stackFiniteLocallyFree_trans N f).hom.hom.val.app (op ⊤) wN1 =
    ((Scheme.Modules.pullbackId y0.base).hom.app (N.pullback y0).obj).val.app (op ⊤)
      ((N.pullbackIso y0).hom.app (op (Over.mk (𝟙 y0)))
        ((N.pullbackIso x0).inv.app (op (Over.mk f))
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x0))).val.app (op ⊤) wN1))) at htopN'
  rw [htopN', hpidN, hNiso, hcancelN] at h1
  exact h1

end CarrierLift

end HodgeAtoms.Stack

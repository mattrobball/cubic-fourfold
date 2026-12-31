module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift_main

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierToEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
/-- At every test scheme `x`, the étale-to-Zariski direct image cannot distinguish `φ` from
`stackFiniteLocallyFree_toEtaleMap (etaleMap_carrierMap ... φ)` after pulling back along
`projectiveBundlePoint x` and composing with `stackFiniteLocallyFree_etalePullbackComparison`. -/
theorem etaleMap_carrierMap_directImage_eq
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    let g := projectiveBundlePoint x
    let hT := schemeStack_isDeligneMumford x.base
    let L := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hY hT)
    let toY := SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom
    let D := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)
    D.map (L.map (toY.map φ) ≫ stackFiniteLocallyFree_etalePullbackComparison g hY hT N) =
      D.map (L.map (toY.map (stackFiniteLocallyFree_toEtaleMap
          (etaleMap_carrierMap Y hY M N hM hN φ))) ≫
        stackFiniteLocallyFree_etalePullbackComparison g hY hT N) := by
  intro g hT L toY D
  let Φ := etaleMap_carrierMap Y hY M N hM hN φ
  let eM := projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale M) g
  have h1 := congrArg (· ≫ stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y N x)
    (etaleMap_schemeMap_lift Y hY M N hM hN φ x)
  rw [Category.assoc, etaleMap_carrierMap_liftPullbackToEtale Y hY M N hM hN φ x,
    ← Category.assoc, stackProjectiveBundle_etalePullbackToLiftPullback_comp_lift Y hY M x] at h1
  conv_rhs at h1 =>
    rw [Category.assoc, stackProjectiveBundle_etalePullbackToLiftPullback_comp_lift Y hY N x]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
  rw [← Category.assoc, ← Category.assoc] at h1
  have h1' := (cancel_mono (eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y N x).symm)).1 h1
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp] at h1'
  have h2 : D.map eM.hom ≫
      D.map (L.map (toY.map φ) ≫ stackFiniteLocallyFree_etalePullbackComparison g hY hT N) =
      D.map eM.hom ≫
      D.map (L.map (toY.map (stackFiniteLocallyFree_toEtaleMap Φ)) ≫
        stackFiniteLocallyFree_etalePullbackComparison g hY hT N) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine (?_ : _ = _).trans (h1'.symm.trans ?_)
    · congr 1
      simp only [etaleMap_testEtaleMap_def, Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    · congr 1
      rw [Category.assoc, ← stackFiniteLocallyFree_etalePullbackComparison_naturality g hY hT Φ]
  have : IsIso (D.map eM.hom) := inferInstance
  exact (cancel_epi (D.map eM.hom)).1 h2

/-- Canonical section pair over `W = G.obj ⊤` associated to a scheme point `j` of `V`. -/
def etaleElem_topSectionPair
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (j : V.V.obj.Elements) :
    let x := etaleElemToCoGroth V j
    let T := x.base
    let g := projectiveBundlePoint x
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    ((sectionPairFunctor g hY hT).obj V).obj.obj (op (G.obj ⊤)) := by
  intro x T g hT chart G
  let ι : (⊤ : T.Opens).toScheme ⟶ T := (⊤ : T.Opens).ι
  let φ_sp : (G.obj ⊤).V ⟶ V.V := ⟨yoneda.map ι ≫ yonedaEquiv.symm j.2⟩
  let η₀ : (schemeStack T).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (ofPresheafHom (yonedaEquiv.symm j.2)) ≫ V.v
  have heval : (Pseudofunctor.yonedaEvaluation Y.X.toSchPseudofunctor T).obj η₀ = x.fiber := by
    change (V.v.app ⟨op T⟩).toFunctor.obj
      (ULift.up (Discrete.mk (V.V.obj.map (𝟙 T).op j.2))) =
      (V.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    simp only [op_id, CategoryTheory.Functor.map_id]
    rfl
  let η₁ : η₀ ≅ g :=
    Pseudofunctor.yonedaUnitIsoApp Y.X.toSchPseudofunctor T η₀ ≪≫
      (Pseudofunctor.yonedaPullback Y.X.toSchPseudofunctor T).mapIso (eqToIso heval)
  have hW : (G.obj ⊤).v =
      (ofPresheafHom (yoneda.map ι)) ≫
        (𝟙 (schemeStack T).toSchPseudofunctor :
          (schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) := by
    change (ofPresheafHom (yoneda.map ι)).vcomp chart.v = _
    rw [schemeEtaleComparisonFunctor_id_obj_v T]
    rfl
  let hComp : ofPresheafHom φ_sp.hom ≅
      ofPresheafHom (yoneda.map ι) ≫ ofPresheafHom (yonedaEquiv.symm j.2) :=
    Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map ι) (yonedaEquiv.symm j.2)
  let η : (ofPresheafHom φ_sp.hom) ≫ V.v ≅ (G.obj ⊤).v ≫ g :=
    Bicategory.whiskerRightIso hComp V.v ≪≫
      Bicategory.associator (ofPresheafHom (yoneda.map ι))
        (ofPresheafHom (yonedaEquiv.symm j.2)) V.v ≪≫
      Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map ι)) η₁ ≪≫
      (Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map ι)) (Bicategory.leftUnitor g)).symm ≪≫
      (Bicategory.associator (ofPresheafHom (yoneda.map ι))
        (𝟙 (schemeStack T).toSchPseudofunctor) g).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hW.symm) g
  exact ⟨φ_sp, η⟩

end CarrierToEtale

end HodgeAtoms.Stack

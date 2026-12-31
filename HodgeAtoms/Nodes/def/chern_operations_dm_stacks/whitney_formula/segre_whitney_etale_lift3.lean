module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.TargetChange
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift2_map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

-- (no local uliftCategory instance: it made statement elaboration whnf-timeout in lift_main)

/-- Congruence for evaluation of étale-to-Zariski direct images: if two morphisms have
equal direct images, their evaluations at a cast section over the top open agree.
Stated over plain sheaves so the concrete terms enter only as arguments. -/
theorem directImage_map_eval_congr_aux (T : Scheme.{u})
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing
        (schemeStack T).toSchPseudofunctor))}
    (f f' : A ⟶ B)
    (h : (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map f =
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map f')
    (t : A.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
      ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj ⊤))) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map f).val.app
        (op (AsSmall.up.obj ⊤))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top T A ⊤).symm t) =
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map f').val.app
        (op (AsSmall.up.obj ⊤))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top T A ⊤).symm t) := by
  rw [h]

/-- Evaluation of the étale-to-Zariski direct image of a pulled-back morphism composed
with the étale pullback comparison on a basic pullback section, over plain variables
(the `hEval` step of `etaleMap_carrierMap_toEtaleMap`, extracted so that the concrete
stack terms enter only as arguments). -/
theorem etaleMap_carrierMap_directImage_eval_aux
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M N : StackFiniteLocallyFreeModule Y.X)
    (ψ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (r : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier V))
    (hr : (ψ.val.app (op V)).hom (stackFiniteLocallyFree_toEtaleSection M (op V) s) =
      stackFiniteLocallyFree_toEtaleSection N (op V) r)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (p : ((sectionPairFunctor (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base)).obj V).obj.obj (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤))) :
    (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x.base)).map
        ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map ψ) ≫
        stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base) N)).val.app
        (op (AsSmall.up.obj ⊤))).hom
      (cast (etaleZariskiDirectImage_obj_eq_top x.base _ ⊤).symm
        (stackFiniteLocallyFree_etalePullbackBasicSection (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base) M V s ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤) p)) =
    cast (etaleZariskiDirectImage_obj_eq_top x.base _ ⊤).symm
      (cast (sheafOfModules_restrictScalars_obj_eq_gen
          (structureSheafComparison (schemeStack x.base)).hom
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)) (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤))).symm
        (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N) (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤))
          (stackFiniteLocallyFree_etalePullbackSection (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base) N V r ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤) p))) := by
  rw [etaleZariskiDirectImage_map_app_cast_open x.base _ ⊤ _,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    etalePullbackBasicSection_map (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base) M N ψ V s r hr ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤) p]
  exact congrArg (cast (etaleZariskiDirectImage_obj_eq_top x.base _ ⊤).symm)
    ((stackFiniteLocallyFree_etalePullbackComparison_basic (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base) N V r ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤) p).trans
      (cast_restrictScalars_symm_eq (structureSheafComparison (schemeStack x.base)).hom
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) N)) (op ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤)) _))

section CarrierToEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
/-- The lifted carrier morphism recovers the original small étale morphism. -/
theorem etaleMap_carrierMap_toEtaleMap
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N) :
    stackFiniteLocallyFree_toEtaleMap (etaleMap_carrierMap Y hY M N hM hN φ) = φ := by
  let Φ := etaleMap_carrierMap Y hY M N hM hN φ
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  obtain ⟨s, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M V).2 u
  obtain ⟨t, ht⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective N V).2
    ((φ.val.app V).hom (stackFiniteLocallyFree_toEtaleSection M V s))
  let t' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier V.unop) :=
    (stackFiniteLocallyFree_toEtalePresheafMap Φ).app V s
  have ht' : ((stackFiniteLocallyFree_toEtaleMap Φ).val.app V).hom
      (stackFiniteLocallyFree_toEtaleSection M V s) =
      stackFiniteLocallyFree_toEtaleSection N V t' :=
    stackFiniteLocallyFree_toEtaleMap_section Φ V s t'
      (fun j => (stackFiniteLocallyFree_toEtalePresheafMap_app_apply Φ V s j).symm)
  with_reducible rw [ht', ← ht]
  with_reducible congr 1
  with_reducible apply Subtype.ext
  with_reducible funext j
  let x := etaleElemToCoGroth V.unop j
  let T := x.base
  let g := projectiveBundlePoint x
  let hT := schemeStack_isDeligneMumford T
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
  let W := G.obj ⊤
  let Utop : (AsSmall.{u + 1} T.Opens)ᵒᵖ := op (AsSmall.up.obj ⊤)
  let p := etaleElem_topSectionPair Y hY V.unop j
  let b := stackFiniteLocallyFree_etalePullbackBasicSection g hY hT M V.unop s W p
  let bCast := cast (etaleZariskiDirectImage_obj_eq_top T _ ⊤).symm b
  have hD := directImage_map_eval_congr_aux x.base
    (((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map φ) ≫
      stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base) N))
    (((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap Φ)) ≫
      stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base) N))
    (etaleMap_carrierMap_directImage_eq Y hY M N hM hN φ x)
    (stackFiniteLocallyFree_etalePullbackBasicSection (projectiveBundlePoint x) hY
      (schemeStack_isDeligneMumford x.base) M V.unop s ((zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
      ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale).obj ⊤) p)
  have hEvalφ := etaleMap_carrierMap_directImage_eval_aux Y hY M N φ V.unop s t ht.symm x p
  have hEvalΦ := etaleMap_carrierMap_directImage_eval_aux Y hY M N
    (stackFiniteLocallyFree_toEtaleMap Φ) V.unop s t' ht' x p
  have hSecEqRaw := hEvalφ.symm.trans (hD.trans hEvalΦ)
  have hCastInj : ∀ {α β : Type (u + 1)} (h : α = β) {a b : α},
      cast h a = cast h b → a = b := by
    intro α β h a b hab; cases h; exact hab
  have hSecEq :
      stackFiniteLocallyFree_etalePullbackSection g hY hT N V.unop t W p =
        stackFiniteLocallyFree_etalePullbackSection g hY hT N V.unop t' W p :=
    (stackFiniteLocallyFree_toEtaleSection_bijective
      (stackFiniteLocallyFree_pullback g N) (op W)).1
      (hCastInj _ (hCastInj _ hSecEqRaw))
  -- Evaluate at the identity point `j_top` of `W = (⊤ : T.Opens).toScheme`.
  let j_top : W.V.obj.Elements := W.V.obj.elementsMk (op (⊤ : T.Opens).toScheme) (𝟙 (⊤ : T.Opens).toScheme)
  with_reducible have hAtTop := congrArg (fun k => k.1 j_top) hSecEq
  with_reducible rw [stackFiniteLocallyFree_etalePullbackSection_apply,
    stackFiniteLocallyFree_etalePullbackSection_apply] at hAtTop
  let a_top : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j_top) ⟶
      etaleElemToCoGroth V.unop ((NatTrans.mapElements p.1.hom).obj j_top) :=
    { base := 𝟙 j_top.1.unop
      fiber := (p.2.inv.as.app ⟨j_top.1⟩).toNatTrans.app (ULift.up (Discrete.mk j_top.2)) ≫
        (Y.X.toSchPseudofunctor.mapId ⟨j_top.1⟩).inv.toNatTrans.app _ }
  haveI : IsGroupoid (Y.X.toSchPseudofunctor.obj ⟨j_top.1⟩) := Y.X.isGroupoid _
  haveI : IsIso a_top.fiber := inferInstance
  haveI : (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor).IsStronglyCartesian
      a_top.base a_top :=
    Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber a_top
  haveI : IsIso a_top.base := by
    rw [show a_top.base = 𝟙 j_top.1.unop from rfl]
    exact ⟨⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩⟩
  haveI : IsIso a_top :=
    CategoryTheory.Functor.IsStronglyCartesian.isIso_of_base_isIso (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor) a_top.base a_top
  let a_top_iso : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth W j_top) ≅
      etaleElemToCoGroth V.unop ((NatTrans.mapElements p.1.hom).obj j_top) :=
    asIso a_top
  have hMapInj : Function.Injective (N.carrier.val.presheaf.map a_top.op) := by
    have hcomp : ∀ z, N.carrier.val.presheaf.map a_top_iso.inv.op
        (N.carrier.val.presheaf.map a_top.op z) = z := by
      intro z
      have h : a_top.op ≫ a_top_iso.inv.op = 𝟙 _ := by
        rw [← op_comp]
        exact congrArg Opposite.op a_top_iso.inv_hom_id
      have hz := CategoryTheory.ConcreteCategory.congr_hom
        (congrArg (fun f => N.carrier.val.presheaf.map f) h) z
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hz
      exact hz
    exact Function.LeftInverse.injective hcomp
  have hTopImg : t.1 ((NatTrans.mapElements p.1.hom).obj j_top) =
      t'.1 ((NatTrans.mapElements p.1.hom).obj j_top) :=
    hMapInj hAtTop
  -- Transport from `(⊤ : T.Opens).toScheme` back to `T` along the isomorphism `(⊤ : T.Opens).ι`.
  haveI : IsIso (⊤ : T.Opens).ι :=
    Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.isIso_top_ι T
  let e_inv : j ⟶ (NatTrans.mapElements p.1.hom).obj j_top :=
    { hom := (⊤ : T.Opens).ι.op
      map_val := by
        show V.unop.V.obj.map (⊤ : T.Opens).ι.op j.2 =
          (p.1.hom.app (op (⊤ : T.Opens).toScheme)) (𝟙 (⊤ : T.Opens).toScheme)
        exact etaleElem_topSectionPair_map_val Y hY V.unop j }
  let e_inv_inv : (NatTrans.mapElements p.1.hom).obj j_top ⟶ j :=
    { hom := (inv (⊤ : T.Opens).ι).op
      map_val := etaleElem_topSectionPair_map_val_inv Y hY V.unop j }
  have ht_compat := t.2 e_inv_inv
  have ht'_compat := t'.2 e_inv_inv
  rw [hTopImg] at ht_compat
  exact ht'_compat.symm.trans ht_compat

end CarrierToEtale

end HodgeAtoms.Stack

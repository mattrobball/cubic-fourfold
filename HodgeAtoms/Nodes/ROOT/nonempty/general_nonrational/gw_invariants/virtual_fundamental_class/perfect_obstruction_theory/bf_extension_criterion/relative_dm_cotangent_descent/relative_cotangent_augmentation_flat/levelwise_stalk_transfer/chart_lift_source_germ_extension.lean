module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api

public section

namespace HodgeAtoms.Stack

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

/-- Restriction compatibility of the chart-lift source cocone maps. -/
theorem chartLiftSourceGermExtension_restrict (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
        (chartLiftSourceDiagram hS f hf a p).obj k)
    {T : CommRingCat.{u + 1}} (b : colimit (chartLiftSourceDiagram hS f hf a p) ⟶ T) :
    ∀ {U' U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
      (g : U' ⟶ U) (x' : p.fiber.obj U') (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (ℓ : relativeCechEtaleLift hS f hf a U V) (s : globalFunctions V.V.obj),
      (eqToHom (j ⟨U', x', V, relativeCechEtaleLift.restrict hS f hf a g (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ⟩) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) ⟨U', x', V, relativeCechEtaleLift.restrict hS f hf a g (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ⟩ ≫ b).hom s =
      (eqToHom (j ⟨U, p.fiber.map g x', V, ℓ⟩) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) ⟨U, p.fiber.map g x', V, ℓ⟩ ≫ b).hom s := by
    intro U' U g x' V ℓ s
    let k₁ : ChartLift hS f hf a p := ⟨U, p.fiber.map g x', V, ℓ⟩
    let k₂ : ChartLift hS f hf a p := ⟨U', x', V,
      relativeCechEtaleLift.restrict hS f hf a g
        (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ⟩
    have hres : ∀ {U₁ U₂ : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U₁ ⟶ U₂)
        {V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (e' : relativeCechEtaleObjectAugmentation hS f hf a U₁ ≅
          HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
            relativeCechEtaleObjectAugmentation hS f hf a U₂)
        (q : relativeCechEtaleLift hS f hf a U₂ V')
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (y : U₁.obj.left.obj.obj T.as),
        ((relativeCechEtaleLiftRestrict hS f hf a r e'
            ⟨q.liftedMap, q.comparison⟩).2.hom.as.app
            T).toNatTrans.app ⟨⟨y⟩⟩ =
          (e'.hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩ ≫
            (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.hom.left.hom.app T.as y⟩⟩ := by
      intro U₁ U₂ r V' e' q T y
      dsimp only [relativeCechEtaleLiftRestrict, Iso.trans_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
        Cat.whiskerRight_app, Cat.associator_inv_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
      rfl
    have hw : (SimplicialSpaceEtaleSite.source).map g ≫ ℓ.liftedMap =
        (relativeCechEtaleLift.restrict hS f hf a g
          (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ).liftedMap ≫ 𝟙 V.V := by
      have hsrc : (SimplicialSpaceEtaleSite.source).map g = g.hom.left := rfl
      rw [hsrc, Category.comp_id]
      rfl
    let c : chartLiftCommaObj hS f hf a p k₂ ⟶ chartLiftCommaObj hS f hf a p k₁ :=
      { left := ⟨g, rfl⟩, right := 𝟙 V, w := hw }
    let h : k₁ ⟶ k₂ :=
      ⟨⟨c.op⟩, by
      apply CategoryTheory.Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext pt
      cases pt with | up pt =>
      cases pt with | mk y =>
      have hidEt : ∀ (pt' : (ofAlgSpace V.V).toSchPseudofunctor.obj T),
          (((EtaleSiteHom.iso (𝟙 V)).hom.as.app T).toNatTrans.app pt') = 𝟙 _ := by
        intro pt'
        cases pt' with | up pt' =>
        cases pt' with | mk z =>
        rfl
      have hcompEq : ∀ (hw : (relativeCechEtaleLift.restrict hS f hf a g
              (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ).liftedMap.hom ≫
              (EtaleSiteHom.φ (𝟙 V)).hom =
            ((SimplicialSpaceEtaleSite.source).map g).hom ≫ ℓ.liftedMap.hom)
          (pt' : (ofAlgSpace U'.obj.left).toSchPseudofunctor.obj T),
          (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw).hom.as.app
            T).toNatTrans.app pt') = 𝟙 _ := by
        intro hw pt'
        cases pt' with | up pt' =>
        cases pt' with | mk z =>
        exact Subsingleton.elim _ _
      have hpushL : ∀ (lm : U'.obj.left ⟶ V.V)
          (hw : lm.hom ≫ (EtaleSiteHom.φ (𝟙 V)).hom =
            ((SimplicialSpaceEtaleSite.source).map g).hom ≫ ℓ.liftedMap.hom)
          (cmp : relativeCechEtaleObjectAugmentation hS f hf a U' ≅
            HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
              (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace U'.obj.left).toSchPseudofunctor.obj T),
          ((cmp ≪≫ Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom lm.hom)
                (EtaleSiteHom.iso (𝟙 V)) ≪≫
              (Bicategory.associator _ _ _).symm ≪≫
              Bicategory.whiskerRightIso
                (show (HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
                      HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ (𝟙 V)).hom) ≅
                    (HodgeAtoms.Stack.ofPresheafHom
                        ((SimplicialSpaceEtaleSite.source).map g).hom ≫
                      HodgeAtoms.Stack.ofPresheafHom ℓ.liftedMap.hom) from
                  CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app
              T).toNatTrans.app pt =
            (cmp.hom.as.app T).toNatTrans.app pt ≫
              ((EtaleSiteHom.iso (𝟙 V)).hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom lm.hom).app T).toFunctor.obj pt) ≫
              ((Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ (𝟙 V)).hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                          ((SimplicialSpaceEtaleSite.source).map g).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom ℓ.liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                  (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app
                T).toNatTrans.app pt := by
        intro lm hw cmp pt
        dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
          Cat.whiskerRight_app]
        try erw [Cat.associator_inv_app]
        try erw [Cat.associator_hom_app]
        erw [hidEt]
        try erw [Category.id_comp]
        try erw [Category.id_comp]
      have hpushR : ∀ (e' : relativeCechEtaleObjectAugmentation hS f hf a U' ≅
            HodgeAtoms.Stack.ofPresheafHom g.hom.left.hom ≫
              relativeCechEtaleObjectAugmentation hS f hf a U)
          (c' : relativeCechEtaleObjectAugmentation hS f hf a U ≅
            HodgeAtoms.Stack.ofPresheafHom ℓ.liftedMap.hom ≫
              (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace U'.obj.left).toSchPseudofunctor.obj T),
          ((e' ≪≫ Bicategory.whiskerLeftIso
              (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom) c' ≪≫
            (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app pt =
            (e'.hom.as.app T).toNatTrans.app pt ≫
              (c'.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map g).hom).app
                    T).toFunctor.obj pt) := by
        intro e' c' pt
        dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
        simp only [eqToHom_refl]
        erw [Category.comp_id]
        rfl
      erw [hpushL, hpushR, hres, hidEt, Cat.whiskerRight_app, hcompEq]
      try erw [eqToHom_refl]
      try erw [CategoryTheory.Functor.map_id]
      try erw [Category.id_comp]
      try erw [Category.comp_id]
      rfl⟩
    have hmapPt : ((chartLiftSourceDiagram hS f hf a p).map h).hom
        ((eqToHom (j k₁)).hom s) = (eqToHom (j k₂)).hom s := by
      have h1 := chartLiftSourceDiagram_map_hom hS f hf a j h s
      have hcomp : eqToHom (j k₂).symm ≫ eqToHom (j k₂) = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have hcancel : ∀ z : (chartLiftSourceDiagram hS f hf a p).obj k₂,
          (eqToHom (j k₂)).hom ((eqToHom (j k₂).symm).hom z) = z :=
        fun z => ConcreteCategory.congr_hom hcomp z
      have h2 := congrArg (fun z => (eqToHom (j k₂)).hom z) h1
      rw [hcancel] at h2
      rw [h2]
      congr 1
      show globalFunctionsMap (EtaleSiteHom.φ (𝟙 V)).hom s = s
      rw [show (EtaleSiteHom.φ (𝟙 V)).hom = 𝟙 (V.V.obj) from rfl, globalFunctionsMap_id]
      rfl
    have hcocone := colimit.w (chartLiftSourceDiagram hS f hf a p) h
    show ((colimit.ι _ k₂ ≫ b).hom) ((eqToHom (j k₂)).hom s) =
      ((colimit.ι _ k₁ ≫ b).hom) ((eqToHom (j k₁)).hom s)
    rw [← hmapPt]
    exact congrArg (fun φ => (φ ≫ b).hom ((eqToHom (j k₁)).hom s)) hcocone

/-- A source cocone respects postcomposition of the étale chart. -/
private theorem chartLiftSourceGermExtension_postcompose (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
        (chartLiftSourceDiagram hS f hf a p).obj k)
    {T : CommRingCat.{u + 1}} (b : colimit (chartLiftSourceDiagram hS f hf a p) ⟶ T) :
    let e : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) ⟶ T :=
      fun k => eqToHom (j k) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) k ≫ b
    ∀ {V' V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : V' ⟶ V)
      (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
      (x : p.fiber.obj U) (ℓ : relativeCechEtaleLift hS f hf a U V')
      (s : globalFunctions V.V.obj),
      (e ⟨U, x, V, relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ⟩).hom s =
      (e ⟨U, x, V', ℓ⟩).hom (globalFunctionsMap φ.φ.hom s) := by
  intro e
  · intro V' V φ U x ℓ s
    have haug : ∀ (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T.as),
        ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 U)).hom.as.app
          T).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ := by
      intro U T x
      rcases T with ⟨T⟩
      rcases T with ⟨T⟩
      let T' : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ := ⟨op T⟩
      let i := U.obj.right
      let e := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
      let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (i.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (i.unop.len + 1)) a.map)
      let y : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (relativeCechAlgebraicSpaceModels hS f hf a i).1.1).obj (op T) :=
        U.obj.hom.hom.app (op T) x
      let z := (e.inv.app T').toFunctor.obj ⟨⟨y⟩⟩
      have hsrc :
          ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app
            T').toNatTrans.app ⟨⟨y⟩⟩ =
            (p.app T').toFunctor.map ((e.unit.hom.as.app T').toNatTrans.app z) := by
        rw [relativeCechSourceAugmentationNaturality_eq hS f hf a (𝟙 i)]
        dsimp only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
          Bicategory.whiskerRightIso_inv]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Cat.whiskerLeft_app, Cat.whiskerLeft_app, Cat.whiskerLeft_app,
          Cat.whiskerLeft_app, Cat.whiskerRight_app]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
          Cat.leftUnitor_inv_app, Cat.associator_hom_app]
        simp only [eqToHom_refl, Iso.symm_inv]
        have hmap_id :
            ((mapNatTransHomOfStrongTransIso
              (e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1}
                (C := AlgebraicGeometry.Scheme.{u})
                (fun k => (SemiSimplexCategory.toSimplexCategory ⋙
                  forget SimplexCategory).map (𝟙 i).unop k)
                f a.map ≫ e.hom)).inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ = 𝟙 _ := rfl
        erw [hmap_id]
        have hfid :
            ((e.inv ≫ p).app T').toFunctor.map
              (𝟙 (((e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1}
                (C := AlgebraicGeometry.Scheme.{u})
                (fun k => (SemiSimplexCategory.toSimplexCategory ⋙
                  forget SimplexCategory).map (𝟙 i).unop k)
                f a.map ≫ e.hom).app T').toFunctor.obj ⟨⟨y⟩⟩)) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        erw [hfid, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
        rfl
      have htri :
          (e.unit.hom.as.app T').toNatTrans.app z ≫
            (e.inv.app T').toFunctor.map ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩) =
          𝟙 z := by
        let y' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
              (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj T' := ⟨⟨y⟩⟩
        have hzig :
            (Bicategory.whiskerLeft e.inv e.unit.hom) ≫
                (Bicategory.associator e.inv e.hom e.inv).inv ≫
                (Bicategory.whiskerRight e.counit.hom e.inv) =
              (Bicategory.rightUnitor e.inv).hom ≫ (Bicategory.leftUnitor e.inv).inv := by
          rw [← e.right_triangle_hom]
          dsimp only [Bicategory.rightZigzag]
          bicategory
        have h := congrArg (fun α => (α.as.app T').toNatTrans.app y') hzig
        have hrhs :
            (((Bicategory.rightUnitor e.inv).hom ≫
              (Bicategory.leftUnitor e.inv).inv).as.app T').toNatTrans.app y' = 𝟙 z := by
          erw [Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app]
          simp only [eqToHom_refl]
          exact Category.id_comp _
        rw [hrhs] at h
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_inv_app] at h
        simp only [eqToHom_refl] at h
        erw [Category.id_comp] at h
        exact h
      have hstep :
          ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 U)).hom.as.app
              T').toNatTrans.app ⟨⟨x⟩⟩ =
            ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app
                T').toNatTrans.app ⟨⟨y⟩⟩ ≫
              (p.app T').toFunctor.map ((e.inv.app T').toFunctor.map
                ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩)) := by
        have hgen : ∀ (e_nat : HodgeAtoms.Stack.ofPresheafHom
              (((strictifyRepresentedDiagram
                (relativeCechDiagram.{u + 1, u, u, u + 1}
                  (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map
                  (InducedCategory.Hom.hom (𝟙 U)).right).hom) ≫
              relativeCechSourceAugmentation hS f hf a i ≅
              relativeCechSourceAugmentation hS f hf a i)
            (h_iso : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
                HodgeAtoms.Stack.ofPresheafHom
                  (((strictifyRepresentedDiagram
                    (relativeCechDiagram.{u + 1, u, u, u + 1}
                      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map
                      (InducedCategory.Hom.hom (𝟙 U)).right).hom) ≅
                HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom (𝟙 U)).left.hom ≫
                  HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom),
            ((Bicategory.whiskerLeftIso
                  (HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom) e_nat.symm ≪≫
                (Bicategory.associator _ _ _).symm ≪≫
                Bicategory.whiskerRightIso h_iso
                  (relativeCechSourceAugmentation hS f hf a i) ≪≫
                Bicategory.associator _ _ _).hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ =
              (e_nat.inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ ≫
                (p.app T').toFunctor.map
                  ((e.inv.app T').toFunctor.map
                    ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩)) := by
          intro e_nat h_iso
          dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
            Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app,
            Cat.associator_hom_app]
          erw [Category.comp_id]
          simp only [eqToHom_refl]
          erw [Category.id_comp]
          congr 1
          change ((relativeCechSourceAugmentation hS f hf a i).app T').toFunctor.map _ =
            ((relativeCechSourceAugmentation hS f hf a i).app T').toFunctor.map _
          congr 1
          have heq_hom : ∀ (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
                (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj (.mk (op T)))
              (φ ψ : M ⟶ N), φ = ψ := fun _ _ _ _ => Subsingleton.elim _ _
          exact heq_hom _ _ _ _
        rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a (𝟙 U)]
        exact hgen (relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)) _
      show ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 U)).hom.as.app
        T').toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _
      erw [hstep, hsrc, ← CategoryTheory.Functor.map_comp, htri]
      exact CategoryTheory.Functor.map_id (p.app T').toFunctor z
    have hw : (SimplicialSpaceEtaleSite.source).map (𝟙 U) ≫
          (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap =
        ℓ.liftedMap ≫ φ.φ := by
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans rfl
    let k₁ : ChartLift hS f hf a p := ⟨U, x, V,
      relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ⟩
    let k₂ : ChartLift hS f hf a p := ⟨U, x, V', ℓ⟩
    let c : chartLiftCommaObj hS f hf a p k₂ ⟶ chartLiftCommaObj hS f hf a p k₁ :=
      { left := ⟨𝟙 U, by rw [CategoryTheory.Functor.map_id]; rfl⟩, right := φ, w := hw }
    let h : k₁ ⟶ k₂ :=
      ⟨⟨c.op⟩, by
      apply CategoryTheory.Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      ext pt
      cases pt with | up pt =>
      cases pt with | mk y =>
      have hpost : ∀ {U₀ : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
          {V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ' : V₁ ⟶ V₂)
          (q : relativeCechEtaleLift hS f hf a U₀ V₁)
          (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
          (y : U₀.obj.left.obj.obj T.as),
          ((relativeCechEtaleLiftPostcompose hS f hf a hX φ' q).comparison.hom.as.app
              T).toNatTrans.app ⟨⟨y⟩⟩ =
            (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨y⟩⟩ ≫
              (φ'.α T.as (q.liftedMap.hom.app T.as y)).hom := by
        intro U₀ V₁ V₂ φ' q T y
        rfl
      have hiso : ∀ {V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ' : V₁ ⟶ V₂)
          (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (z : V₁.V.obj.obj T.as),
          ((φ'.iso.hom.as.app T).toNatTrans.app ⟨⟨z⟩⟩) = (φ'.α T.as z).hom := by
        intro V₁ V₂ φ' T z
        exact (congrArg (fun m => m.toNatTrans.app ⟨⟨z⟩⟩)
          (Pseudofunctor.StrongTrans.isoApp_hom φ'.iso T)).symm
      have hcompEq : ∀ (hw : ℓ.liftedMap.hom ≫ φ.φ.hom =
            ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
              (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap.hom)
          (pt' : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T),
          (((CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw).hom.as.app
            T).toNatTrans.app pt') = 𝟙 _ := by
        intro hw pt'
        cases pt' with | up pt' =>
        cases pt' with | mk z =>
        exact Subsingleton.elim _ _
      have hpushL : ∀ (φ' : V' ⟶ V) (lm : U.obj.left ⟶ V'.V)
          (hw : lm.hom ≫ φ'.φ.hom =
            ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
              (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap.hom)
          (cmp : relativeCechEtaleObjectAugmentation hS f hf a U ≅
            HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
              (V'.v : (ofAlgSpace V'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T),
          ((cmp ≪≫ Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom lm.hom)
                φ'.iso ≪≫
              (Bicategory.associator _ _ _).symm ≪≫
              Bicategory.whiskerRightIso
                (show (HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
                      HodgeAtoms.Stack.ofPresheafHom φ'.φ.hom) ≅
                    (HodgeAtoms.Stack.ofPresheafHom
                        ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
                      HodgeAtoms.Stack.ofPresheafHom
                        (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap.hom) from
                  CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app
              T).toNatTrans.app pt =
            (cmp.hom.as.app T).toNatTrans.app pt ≫
              (φ'.iso.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom lm.hom).app T).toFunctor.obj pt) ≫
              ((Bicategory.whiskerRightIso
                  (show (HodgeAtoms.Stack.ofPresheafHom lm.hom ≫
                        HodgeAtoms.Stack.ofPresheafHom φ'.φ.hom) ≅
                      (HodgeAtoms.Stack.ofPresheafHom
                          ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
                        HodgeAtoms.Stack.ofPresheafHom
                          (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap.hom) from
                    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq hw)
                  (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)).hom.as.app
                T).toNatTrans.app pt := by
        intro φ' lm hw cmp pt
        dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
          Cat.whiskerRight_app]
        try erw [Cat.associator_inv_app]
        try erw [Cat.associator_hom_app]
        erw [hiso]
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
          CategoryTheory.Functor.map_id]
        erw [Category.id_comp]
        rfl
      have hpushR : ∀ (e' : relativeCechEtaleObjectAugmentation hS f hf a U ≅
            HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom ≫
              relativeCechEtaleObjectAugmentation hS f hf a U)
          (c' : relativeCechEtaleObjectAugmentation hS f hf a U ≅
            HodgeAtoms.Stack.ofPresheafHom
              (relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ).liftedMap.hom ≫
              (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor))
          (pt : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T),
          ((e' ≪≫ Bicategory.whiskerLeftIso
              (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom) c' ≪≫
            (Bicategory.associator _ _ _).symm).hom.as.app T).toNatTrans.app pt =
            (e'.hom.as.app T).toNatTrans.app pt ≫
              (c'.hom.as.app T).toNatTrans.app
                (((HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 U)).hom).app
                    T).toFunctor.obj pt) := by
        intro e' c' pt
        dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv_app]
        simp only [eqToHom_refl]
        erw [Category.comp_id]
        rfl
      erw [hpushL]
      erw [hpushR]
      erw [hpost φ ℓ T y]
      erw [hiso φ T (ℓ.liftedMap.hom.app T.as y)]
      erw [Cat.whiskerRight_app]
      erw [hcompEq]
      erw [haug U T y]
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
        CategoryTheory.Functor.map_id]
      dsimp only [k₂, c]
      conv_lhs =>
        arg 2
        arg 2
        erw [CategoryTheory.Functor.map_id]
      erw [Category.comp_id, Category.id_comp]
      rfl⟩
    have hmapPt : ((chartLiftSourceDiagram hS f hf a p).map h).hom
        ((eqToHom (j k₁)).hom s) =
        (eqToHom (j k₂)).hom (globalFunctionsMap φ.φ.hom s) := by
      have h1 := chartLiftSourceDiagram_map_hom hS f hf a j h s
      have hcomp : eqToHom (j k₂).symm ≫ eqToHom (j k₂) = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have hcancel : ∀ z : (chartLiftSourceDiagram hS f hf a p).obj k₂,
          (eqToHom (j k₂)).hom ((eqToHom (j k₂).symm).hom z) = z :=
        fun z => ConcreteCategory.congr_hom hcomp z
      have h2 := congrArg (fun z => (eqToHom (j k₂)).hom z) h1
      rw [hcancel] at h2
      exact h2
    have hcocone := colimit.w (chartLiftSourceDiagram hS f hf a p) h
    show ((colimit.ι _ k₁ ≫ b).hom) ((eqToHom (j k₁)).hom s) =
      ((colimit.ι _ k₂ ≫ b).hom) ((eqToHom (j k₂)).hom (globalFunctionsMap φ.φ.hom s))
    rw [← hmapPt]
    exact (congrArg (fun φ' => (φ' ≫ b).hom ((eqToHom (j k₁)).hom s)) hcocone).symm

set_option profiler true in
/-- A cocone of rings on the source diagram extends uniquely along the evaluated germs. -/
@[blueprint "chart_lift_source_germ_extension"]
theorem chartLiftSourceGermExtension (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (j : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) =
        (chartLiftSourceDiagram hS f hf a p).obj k) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let O := structureSheafCommRing X.toSchPseudofunctor
    let W := (Sheaf.ringedInverseImage ε.geometric).obj O
    let γ := fun k : ChartLift hS f hf a p =>
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op k.V) ≫
      CommRingCat.ofHom (cotangentPulledBackRingSections ε.geometric (A := O) (𝟙 W)
        ((relativeCechLiftIdentification hS f hf a hX k.V).inv.app (op k.U) k.lift)) ≫
      p.toPresheafFiber k.U k.x W.obj
    ∀ (T : CommRingCat.{u + 1}) (b : colimit (chartLiftSourceDiagram hS f hf a p) ⟶ T),
      ∃! r : p.sheafFiber.obj W ⟶ T,
        ∀ k, γ k ≫ r = eqToHom (j k) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) k ≫ b := by
  intro ε O W γ T b
  let ST := p.skyscraperSheaf T
  let YV : AlgebraicSpaceEtaleObject X.toSchPseudofunctor →
      Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) :=
    fun V => (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
      (yoneda.obj V)
  let η := toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)
  let e : ∀ k : ChartLift hS f hf a p, CommRingCat.of (globalFunctions k.V.V.obj) ⟶ T :=
    fun k => eqToHom (j k) ≫ colimit.ι (chartLiftSourceDiagram hS f hf a p) k ≫ b
  let liftId := fun V => relativeCechLiftIdentification hS f hf a hX V
  have hA : ∀ {U' U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
      (g : U' ⟶ U) (x' : p.fiber.obj U') (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (ℓ : relativeCechEtaleLift hS f hf a U V) (s : globalFunctions V.V.obj),
      (e ⟨U', x', V, relativeCechEtaleLift.restrict hS f hf a g
        (relativeCechEtaleAugmentationNaturality hS f hf a g) ℓ⟩).hom s =
      (e ⟨U, p.fiber.map g x', V, ℓ⟩).hom s := by
    intro U' U g x' V ℓ s
    exact chartLiftSourceGermExtension_restrict hS f hf a p j b g x' V ℓ s
  have hB : ∀ {V' V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : V' ⟶ V)
      (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
      (x : p.fiber.obj U) (ℓ : relativeCechEtaleLift hS f hf a U V')
      (s : globalFunctions V.V.obj),
      (e ⟨U, x, V, relativeCechEtaleLiftPostcompose hS f hf a hX φ ℓ⟩).hom s =
      (e ⟨U, x, V', ℓ⟩).hom (globalFunctionsMap φ.φ.hom s) := by
    intro V' V φ U x ℓ s
    exact chartLiftSourceGermExtension_postcompose hS f hf a hX p j b φ U x ℓ s
  have hPiExt : ∀ {U : SimplicialSpaceEtaleSite _} {a b : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj (op U)},
      (∀ x : p.fiber.obj U, (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom a =
        (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom b) → a = b := by
    intro U a b h
    let G := forget CommRingCat.{u + 1}
    let eiso := PreservesProduct.iso G (fun _ : p.fiber.obj U => T)
    have hcomp : TypeCat.ofHom (fun _ : PUnit.{u + 2} => eiso.hom a) =
        TypeCat.ofHom (fun _ : PUnit.{u + 2} => eiso.hom b) := by
      apply Pi.hom_ext
      intro i
      ext _
      change (eiso.hom ≫ Pi.π (fun j => G.obj T) i) a =
        (eiso.hom ≫ Pi.π (fun j => G.obj T) i) b
      rw [PreservesProduct.iso_hom, piComparison_comp_π]
      exact h i
    have he : eiso.hom a = eiso.hom b :=
      ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) hcomp PUnit.unit
    have h1 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) eiso.hom_inv_id a
    have h2 := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) eiso.hom_inv_id b
    exact h1.symm.trans ((congrArg eiso.inv he).trans h2)
  have hπMap : ∀ {U₁ U₂ : SimplicialSpaceEtaleSite _} (g : U₁ ⟶ U₂) (x : p.fiber.obj U₁)
      (z : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj (op U₂)),
      (Limits.Pi.π (fun _ : p.fiber.obj U₁ => T) x).hom ((( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.map g.op) z) =
        (Limits.Pi.π (fun _ : p.fiber.obj U₂ => T) (p.fiber.map g x)).hom z := by
    intro U₁ U₂ g x z
    exact ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u + 1} ↦ X)
      (show ST.obj.map g.op ≫ Limits.Pi.π (fun _ : p.fiber.obj U₁ => T) x =
        Limits.Pi.π (fun _ : p.fiber.obj U₂ => T) (p.fiber.map g x) by
        show (p.skyscraperPresheafFunctor.obj T).map g.op ≫
            Limits.Pi.π (fun _ : p.fiber.obj U₁ => T) x =
          Limits.Pi.π (fun _ : p.fiber.obj U₂ => T) (p.fiber.map g x)
        simp [GrothendieckTopology.Point.skyscraperPresheafFunctor]) z
  let Ψapp : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V))
      (U : (SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))ᵒᵖ),
      (ε.geometric.L.obj (YV V)).obj.obj U → ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj U :=
    fun V s U ℓ => (PreservesProduct.iso (forget CommRingCat.{u + 1})
      (fun _ : p.fiber.obj U.unop => T)).inv
      ((Limits.Pi.lift (fun x => TypeCat.ofHom
        (fun _ : PUnit.{u + 2} =>
          (e ⟨U.unop, x, V, (liftId V).hom.app U ℓ⟩).hom s))) PUnit.unit)
  have hπΨapp : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V))
      (U' : (SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))ᵒᵖ)
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj U')
      (x : p.fiber.obj U'.unop),
      (Limits.Pi.π (fun _ : p.fiber.obj U'.unop => T) x).hom (Ψapp V s U' ℓ) =
        (e ⟨U'.unop, x, V, (liftId V).hom.app U' ℓ⟩).hom s := by
    intro V s U' ℓ x
    let eiso := PreservesProduct.iso (forget CommRingCat.{u + 1})
      (fun _ : p.fiber.obj U'.unop => T)
    have hcomp : (eiso.hom ≫ Limits.Pi.π (fun _ : p.fiber.obj U'.unop =>
          (forget CommRingCat.{u + 1}).obj T) x) (Ψapp V s U' ℓ) =
        (Limits.Pi.π (fun _ : p.fiber.obj U'.unop => T) x).hom (Ψapp V s U' ℓ) := by
      rw [PreservesProduct.iso_hom, piComparison_comp_π]
      rfl
    rw [← hcomp]
    show (Limits.Pi.π (fun _ : p.fiber.obj U'.unop =>
        (forget CommRingCat.{u + 1}).obj T) x) (eiso.hom (Ψapp V s U' ℓ)) = _
    have hinv : eiso.hom (Ψapp V s U' ℓ) =
        (Limits.Pi.lift (fun x => TypeCat.ofHom
          (fun _ : PUnit.{u + 2} =>
            (e ⟨U'.unop, x, V, (liftId V).hom.app U' ℓ⟩).hom s))) PUnit.unit :=
      ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X) eiso.inv_hom_id _
    rw [hinv]
    exact ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
      (Limits.Pi.lift_comp_π (fun x => TypeCat.ofHom
        (fun _ : PUnit.{u + 2} =>
          (e ⟨U'.unop, x, V, (liftId V).hom.app U' ℓ⟩).hom s)) x) PUnit.unit
  let Ψ : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V)),
      ε.geometric.L.obj (YV V) ⟶ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) :=
    fun V s =>
      ObjectProperty.homMk
        { app := fun U => TypeCat.ofHom (Ψapp V s U)
          naturality := by
            intro U₁ U₂ g
            show ((ε.geometric.L.obj (YV V)).obj.map g ≫ TypeCat.ofHom (Ψapp V s U₂)) =
              (TypeCat.ofHom (Ψapp V s U₁) ≫ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.map g)
            ext ℓ
            apply hPiExt
            intro x
            show (Limits.Pi.π (fun _ : p.fiber.obj U₂.unop => T) x).hom
                ((Ψapp V s U₂) (((ε.geometric.L.obj (YV V)).obj.map g) ℓ)) =
              (Limits.Pi.π (fun _ : p.fiber.obj U₂.unop => T) x).hom
                ((( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.map g.unop.op) ((Ψapp V s U₁) ℓ))
            rw [hπΨapp, hπMap, hπΨapp]
            have hnat : (liftId V).hom.app U₂
                (((ε.geometric.L.obj (YV V)).obj.map g) ℓ) =
                (relativeCechEtalePullbackRepresentable hS f hf a V).map g
                  ((liftId V).hom.app U₁ ℓ) :=
              ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
                ((liftId V).hom.naturality g) ℓ
            rw [hnat]
            exact hA g.unop x V ((liftId V).hom.app U₁ ℓ) s }
  have hπΨ : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V))
      (U : SimplicialSpaceEtaleSite _) (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U))
      (x : p.fiber.obj U),
      (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom ((Ψ V s).hom.app (op U) ℓ) =
        (e ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩).hom s := by
    intro V s U ℓ x
    show (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom (Ψapp V s (op U) ℓ) =
      (e ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩).hom s
    exact hπΨapp V s (op U) ℓ x
  let lv : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {X' : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))},
      X'.obj.obj (op V) → (YV V ⟶ X') :=
    fun {V X'} z => ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
      (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm z)
  let sectionOf : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {X' : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))},
      (YV V ⟶ X') → X'.obj.obj (op V) :=
    fun {V X'} f => yonedaEquiv (((sheafificationAdjunction
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv _ _) f)
  have hsectionOf_lv : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {X' : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
      (z : X'.obj.obj (op V)), sectionOf (lv z) = z := by
    intro V X' z
    show yonedaEquiv (((sheafificationAdjunction _ _).homEquiv _ _)
      (((sheafificationAdjunction _ _).homEquiv _ _).symm (yonedaEquiv.symm z))) = z
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hlv_sectionOf : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {X' : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
      (f : YV V ⟶ X'), lv (sectionOf f) = f := by
    intro V X' f
    show ((sheafificationAdjunction _ _).homEquiv _ _).symm
      (yonedaEquiv.symm (yonedaEquiv (((sheafificationAdjunction _ _).homEquiv _ _) f))) = f
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  letI : @BraidedCategory (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Limits.PreservesLimitsOfSize.{0, 0} ε.geometric.R :=
    ε.geometric.adj.rightAdjoint_preservesLimits
  letI : Limits.PreservesFiniteProducts ε.geometric.R := inferInstance
  letI : ε.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts ε.geometric.R
  have hN : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {A B : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
      (φ : A ⟶ B) (z : A.obj.obj (op V)), lv (φ.hom.app (op V) z) = lv z ≫ φ := by
    intro V X X' φ z
    simp only [lv]
    rw [← yonedaEquiv_symm_naturality_right]
    exact (sheafificationAdjunction _ _).homEquiv_naturality_right_symm _ _
  have hNP : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {A B : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))}
      (a : A.obj.obj (op V)) (b : B.obj.obj (op V)),
      lv ((a, b) : (A ⊗ B).obj.obj (op V)) = lift (lv a) (lv b) := by
    intro V X X' a b
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]; exact (hN (fst X X') _).symm
    · rw [lift_snd]; exact (hN (snd X X') _).symm
  let ev : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {X' : Sheaf _ (Type (u + 1))}, (YV V ⟶ ε.geometric.R.obj X') →
      (ε.geometric.L.obj (YV V) ⟶ X') := fun {V X'} f =>
    (ε.geometric.adj.homEquiv _ _).symm f
  have hE2 : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (f1 f2 : YV V ⟶ ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) (m : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ⊗ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ⟶ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )),
      ev (lift f1 f2 ≫ Functor.LaxMonoidal.μ ε.geometric.R ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ≫ ε.geometric.R.map m) =
        lift (ev f1) (ev f2) ≫ m := by
    intro V f1 f2 m
    simp only [ev]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Category.assoc]
      erw [← ε.geometric.adj.counit_naturality (fst ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_fst]
      rw [lift_fst]
    · rw [lift_snd, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Category.assoc]
      erw [← ε.geometric.adj.counit_naturality (snd ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_snd]
      rw [lift_snd]
  have hK2 : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U))
      (m : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ⊗ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ⟶ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) (a b : (ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.obj (op V)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ
        ((Functor.LaxMonoidal.μ ε.geometric.R ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ≫ ε.geometric.R.map m).hom.app
          (op V) (a, b)) =
      m.hom.app (op U) (evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ a,
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ b) := by
    intro V U ℓ m a b
    change (ev (lv _)).hom.app (op U) ℓ = _
    erw [hN (Functor.LaxMonoidal.μ ε.geometric.R ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ≫ ε.geometric.R.map m) ((a, b) : _ × _),
      hNP, hE2]
    rfl
  have hE0 : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (f : YV V ⟶ 𝟙_ (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))))
      (m : 𝟙_ (Sheaf _ (Type (u + 1))) ⟶ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )),
      ev (f ≫ Functor.LaxMonoidal.ε ε.geometric.R ≫ ε.geometric.R.map m) = toUnit _ ≫ m := by
    intro V f m
    simp only [ev]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
    congr 1
  have hK0 : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U))
      (m : 𝟙_ (Sheaf _ (Type (u + 1))) ⟶ ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))
      (u : (𝟙_ (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))).obj.obj (op V)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ
        ((Functor.LaxMonoidal.ε ε.geometric.R ≫ ε.geometric.R.map m).hom.app (op V) u) =
      m.hom.app (op U) ((toUnit (ε.geometric.L.obj (YV V))).hom.app (op U) ℓ) := by
    intro V U ℓ m u
    change (ev (lv _)).hom.app (op U) ℓ = _
    erw [hN (Functor.LaxMonoidal.ε ε.geometric.R ≫ ε.geometric.R.map m) u]
    erw [hE0]
    rfl
  letI : CommRingObj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) :=
    ((Sheaf.sheafCommRingEquivCommRingObj _).functor.obj ST).commRingObj
  letI : RingObj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) := CommRingObj.toRingObj
  letI : MonObj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) := RingObj.toMonObj
  letI : AddGrpObj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) := RingObj.toAddGrpObj
  letI : AddMonObj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) := AddGrpObj.toAddMonObj
  letI (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) :
      CommRing (( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj (op U)) := inferInstanceAs (CommRing (ST.obj.obj (op U)))
  letI (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      CommRing ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.obj (op V)) :=
    inferInstanceAs (CommRing (( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)))
  have hmulDD : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (y₁ y₂ : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)), y₁ * y₂ =
      ((Functor.LaxMonoidal.μ ε.geometric.R ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ≫
        ε.geometric.R.map (MonObj.mul (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )))).hom.app (op V)) (y₁, y₂) := by
    intro V y₁ y₂
    rfl
  have hmulFT : ∀ {U : SimplicialSpaceEtaleSite _} (z₁ z₂ : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj (op U)),
      (MonObj.mul (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))).hom.app (op U) (z₁, z₂) = z₁ * z₂ := by
    intro U z₁ z₂
    rfl
  have haddDD : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (y₁ y₂ : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)), y₁ + y₂ =
      ((Functor.LaxMonoidal.μ ε.geometric.R ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ) ≫
        ε.geometric.R.map (AddMonObj.add (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )))).hom.app (op V)) (y₁, y₂) := by
    intro V y₁ y₂
    rfl
  have haddFT : ∀ {U : SimplicialSpaceEtaleSite _} (z₁ z₂ : ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ).obj.obj (op U)),
      (AddMonObj.add (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))).hom.app (op U) (z₁, z₂) = z₁ + z₂ := by
    intro U z₁ z₂
    rfl
  have honeDD : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (u : (𝟙_ (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))).obj.obj (op V)),
      ((Functor.LaxMonoidal.ε ε.geometric.R ≫
        ε.geometric.R.map (MonObj.one (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )))).hom.app (op V)) u = 1 := by
    intro V u
    rfl
  have honeFT : ∀ {U : SimplicialSpaceEtaleSite _}
      (u : (𝟙_ (Sheaf _ (Type (u + 1)))).obj.obj (op U)),
      (MonObj.one (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))).hom.app (op U) u = 1 := by
    intro U u
    rfl
  have hzeroDD : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (u : (𝟙_ (Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))).obj.obj (op V)),
      ((Functor.LaxMonoidal.ε ε.geometric.R ≫
        ε.geometric.R.map (AddMonObj.zero (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )))).hom.app (op V)) u = 0 := by
    intro V u
    rfl
  have hzeroFT : ∀ {U : SimplicialSpaceEtaleSite _}
      (u : (𝟙_ (Sheaf _ (Type (u + 1)))).obj.obj (op U)),
      (AddMonObj.zero (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))).hom.app (op U) u = 0 := by
    intro U u
    rfl
  have eval_mul : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)) (y₁ y₂ : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ (y₁ * y₂) =
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₁ *
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₂ := by
    intro V U ℓ y₁ y₂
    rw [hmulDD y₁ y₂, hK2 ℓ (MonObj.mul (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))) y₁ y₂, hmulFT]
  have eval_add : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)) (y₁ y₂ : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ (y₁ + y₂) =
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₁ +
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₂ := by
    intro V U ℓ y₁ y₂
    rw [haddDD y₁ y₂, hK2 ℓ (AddMonObj.add (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))) y₁ y₂, haddFT]
  have eval_one : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ 1 = 1 := by
    intro V U ℓ
    have h := hK0 ℓ (MonObj.one (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))) (u := PUnit.unit)
    rw [honeDD, honeFT] at h
    exact h
  have eval_zero : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ 0 = 0 := by
    intro V U ℓ
    have h := hK0 ℓ (AddMonObj.zero (X := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST ))) (u := PUnit.unit)
    rw [hzeroDD, hzeroFT] at h
    exact h
  let Φfun : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V)), ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V) :=
    fun V s => sectionOf ((ε.geometric.adj.homEquiv _ _) (Ψ V s))
  have evalΦ : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V))
      (U : SimplicialSpaceEtaleSite _)
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ (Φfun V s) =
        (Ψ V s).hom.app (op U) ℓ := by
    intro V s U ℓ
    change ((ε.geometric.adj.homEquiv _ _).symm (lv (Φfun V s))).hom.app (op U) ℓ = _
    show ((ε.geometric.adj.homEquiv _ _).symm
      (lv (sectionOf ((ε.geometric.adj.homEquiv _ _) (Ψ V s))))).hom.app (op U) ℓ = _
    rw [hlv_sectionOf, Equiv.symm_apply_apply]
  have hExt : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {y₁ y₂ : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)},
      (∀ (U : SimplicialSpaceEtaleSite _) (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U))
        (x : p.fiber.obj U),
        (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom
          (evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₁) =
        (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom
          (evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₂)) → y₁ = y₂ := by
    intro V y₁ y₂ h
    have hΨ : (ε.geometric.adj.homEquiv _ _).symm (lv y₁) =
        (ε.geometric.adj.homEquiv _ _).symm (lv y₂) := by
      apply Sheaf.hom_ext
      ext U ℓ
      show evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₁ =
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ y₂
      apply hPiExt
      intro x
      exact h U.unop ℓ x
    have hlv : lv y₁ = lv y₂ := by
      have h2 := congrArg ((ε.geometric.adj.homEquiv _ _) ·) hΨ
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    have hh := congrArg (fun q : YV V ⟶ ε.geometric.R.obj
        ((sheafCompose _ (forget CommRingCat.{u + 1})).obj ST) =>
        (sectionOf q : ((Sheaf.ringedDirectImage ε.geometric).obj ST).obj.obj (op V))) hlv
    erw [hsectionOf_lv, hsectionOf_lv] at hh
    exact hh
  let Φhom : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (structurePresheaf X.toSchPseudofunctor).obj (op V) →+* ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V) :=
    fun V =>
      { toFun := Φfun V
        map_one' := by
          apply hExt
          intro U ℓ x
          erw [evalΦ, eval_one, hπΨ]
          erw [map_one, map_one]
        map_mul' := by
          intro s₁ s₂
          apply hExt
          intro U ℓ x
          erw [evalΦ, eval_mul, evalΦ, evalΦ]
          erw [map_mul, hπΨ, hπΨ, hπΨ, map_mul]
        map_zero' := by
          apply hExt
          intro U ℓ x
          erw [evalΦ, eval_zero, hπΨ]
          erw [map_zero, map_zero]
        map_add' := by
          intro s₁ s₂
          apply hExt
          intro U ℓ x
          erw [evalΦ, eval_add, evalΦ, evalΦ]
          erw [map_add, hπΨ, hπΨ, hπΨ, map_add] }
  have hDDmap : ∀ {V' V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : V' ⟶ V)
      (y : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)), (( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.map φ.op).hom y =
      ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.map φ.op) y := by
    intro V' V φ y
    rfl
  have hlv_restr : ∀ {V' V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : V' ⟶ V)
      (y : (ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.obj (op V)),
      lv ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.map φ.op y) =
        (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map φ) ≫ lv y := by
    intro V' V φ y
    apply ((sheafificationAdjunction _ _).homEquiv _ _).injective
    have h1 : ((sheafificationAdjunction _ _).homEquiv _ _) (lv y) =
        yonedaEquiv.symm y :=
      Equiv.apply_symm_apply _ _
    have h2 : ((sheafificationAdjunction _ _).homEquiv _ _)
        (lv ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.map φ.op y)) =
        yonedaEquiv.symm ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.map φ.op y) :=
      Equiv.apply_symm_apply _ _
    rw [h2, Adjunction.homEquiv_naturality_left, h1]
    exact (yonedaEquiv_symm_naturality_left φ (ε.geometric.R.obj ((sheafCompose _ (forget CommRingCat.{u + 1})).obj ST)).obj y).symm
  have evalRmap : ∀ {V' V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : V' ⟶ V)
      {U : SimplicialSpaceEtaleSite _} (ℓ : (ε.geometric.L.obj (YV V')).obj.obj (op U))
      (y : ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.obj (op V)),
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ ((( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.map φ.op).hom y) =
      evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric
        ((ε.geometric.L.map ((presheafToSheaf _ _).map (yoneda.map φ))).hom.app (op U) ℓ)
        y := by
    intro V' V φ U ℓ y
    rw [hDDmap φ y]
    change ((ε.geometric.adj.homEquiv _ _).symm
      (lv ((ε.geometric.R.obj ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )).obj.map φ.op y))).hom.app (op U) ℓ = _
    erw [hlv_restr, Adjunction.homEquiv_naturality_left_symm]
    rfl
  let Φ : structurePresheaf X.toSchPseudofunctor ⟶ ( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj :=
    { app := fun V => by
        cases V with
        | op V =>
          letI : CommRing (((Sheaf.ringedDirectImage ε.geometric).obj ST).obj.obj (op V)) := inferInstance
          exact ConcreteCategory.ofHom (C := CommRingCat) (Φhom V)
      naturality := by
        intro V W φ
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        show Φfun W.unop ((structurePresheaf X.toSchPseudofunctor).map φ |>.hom s) =
          (( (Sheaf.ringedDirectImage ε.geometric).obj ST ).obj.map φ).hom (Φfun V.unop s)
        apply hExt
        intro U ℓ x
        erw [evalΦ, evalRmap φ.unop]
        have hspec := (relativeCechLiftIdentification_spec hS f hf a hX).1 φ.unop U
          ((liftId W.unop).hom.app (op U) ℓ)
        have hinv : (liftId W.unop).inv.app (op U)
            ((liftId W.unop).hom.app (op U) ℓ) = ℓ :=
          congrFun (congrArg (fun α => α.app (op U)) (liftId W.unop).hom_inv_id) ℓ
        rw [hinv] at hspec
        erw [evalΦ]
        simp only [hπΨ]
        erw [hspec]
        exact (hB φ.unop U x _ s).symm }
  have hSheafApply : ∀ (t' : O ⟶ ( (Sheaf.ringedDirectImage ε.geometric).obj ST )) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V)),
      t'.hom.app (op V) (η.app (op V) s) =
        (((sheafificationAdjunction _ CommRingCat.{u + 1}).homEquiv _ _) t').app (op V) s := by
    intro t' V s
    rfl
  let t : O ⟶ ( (Sheaf.ringedDirectImage ε.geometric).obj ST ) := ((sheafificationAdjunction _ CommRingCat.{u + 1}).homEquiv _ _).symm Φ
  have hζt : ((sheafificationAdjunction _ CommRingCat.{u + 1}).homEquiv _ _) t = Φ :=
    Equiv.apply_symm_apply _ _
  have ht_apply : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : (structurePresheaf X.toSchPseudofunctor).obj (op V)),
      t.hom.app (op V) (η.app (op V) s) = Φfun V s := by
    intro V s
    rw [hSheafApply t V s]
    have hΦt : ((sheafificationAdjunction _ CommRingCat.{u + 1}).homEquiv _ _) t = Φ :=
      Equiv.apply_symm_apply _ _
    rw [hΦt]
    rfl
  let θ : (W ⟶ ST) ≃ (O ⟶ (Sheaf.ringedDirectImage ε.geometric).obj ST) :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv O ST
  let ξ : (p.sheafFiber.obj W ⟶ T) ≃ (W ⟶ ST) := p.skyscraperSheafAdjunction.homEquiv W T
  let aMap : W ⟶ ST := θ.symm t
  let r : p.sheafFiber.obj W ⟶ T := ξ.symm aMap
  have hθa : θ aMap = t := Equiv.apply_symm_apply θ t
  have hξr : ξ r = aMap := Equiv.apply_symm_apply ξ aMap
  have θinj : ∀ (v w : W ⟶ ST), θ v = θ w → v = w := fun _ _ h => θ.injective h
  have ξinj : ∀ (v w : p.sheafFiber.obj W ⟶ T), ξ v = ξ w → v = w := fun _ _ h => ξ.injective h
  have hGerm : ∀ (r' : p.sheafFiber.obj W ⟶ T)
      (U : SimplicialSpaceEtaleSite _) (x : p.fiber.obj U) (w : W.obj.obj (op U)),
      r'.hom ((p.toPresheafFiber U x W.obj).hom w) =
        (Limits.Pi.π (fun _ : p.fiber.obj U => T) x).hom
          (((p.skyscraperSheafAdjunction.homEquiv W T) r').hom.app (op U) w) := by
    intro r' U x w
    let c := (p.skyscraperSheafAdjunction.homEquiv W T) r'
    have heq : (p.skyscraperSheafAdjunction.homEquiv W T).symm c =
        p.skyscraperPresheafHomEquiv.symm c.hom :=
      p.skyscraperSheafAdjunction_homEquiv_symm_apply c
    have hg := p.toPresheafFiber_skyscraperPresheafHomEquiv_symm c.hom U x
    rw [← heq, Equiv.symm_apply_apply] at hg
    exact ConcreteCategory.congr_hom hg w
  have hSq : ∀ (a' : W ⟶ ST) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)) (s' : O.obj.obj (op V)),
      (a'.hom.app (op U)) ((cotangentPulledBackRingSections ε.geometric (𝟙 W) ℓ) s') =
        (cotangentPulledBackRingSections ε.geometric a' ℓ) s' := by
    intro a' V U ℓ s'
    have hsq := cotangentPulledBackRingSections_square ε.geometric (𝟙 O) a' (𝟙 W) a'
      (by
        have hid : (Sheaf.ringedInverseImage ε.geometric).map (𝟙 O) = 𝟙 W :=
          (Sheaf.ringedInverseImage ε.geometric).map_id O
        rw [hid, Category.id_comp]) ℓ
    have h := DFunLike.congr_fun hsq s'
    simpa using h
  have hSectionsEval : ∀ (a' : W ⟶ ST) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {U : SimplicialSpaceEtaleSite _}
      (ℓ : (ε.geometric.L.obj (YV V)).obj.obj (op U)) (s' : O.obj.obj (op V)),
      (cotangentPulledBackRingSections ε.geometric a' ℓ) s' =
        evaluateDirectImageSection (F := ( (sheafCompose _ (forget CommRingCat.{u + 1})).obj ST )) ε.geometric ℓ
          (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            ε.geometric).homEquiv _ _ a').hom.app (op V) s') := by
    intro a' V U ℓ s'
    exact Classical.choose_spec (cotangentPulledBackRingSections_exists ε.geometric a' ℓ) s'
  refine ⟨r, ?_, ?_⟩
  · intro k
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    let ℓk : (ε.geometric.L.obj (YV k.V)).obj.obj (op k.U) :=
      (liftId k.V).inv.app (op k.U) k.lift
    have step1 : r.hom ((p.toPresheafFiber k.U k.x W.obj).hom
        ((cotangentPulledBackRingSections ε.geometric (𝟙 W) ℓk) (η.app (op k.V) s))) =
        (e k).hom s := by
      have hra : (p.skyscraperSheafAdjunction.homEquiv W T) r = aMap :=
        Equiv.apply_symm_apply _ _
      have ht : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          ε.geometric).homEquiv _ _ aMap) = t :=
        Equiv.apply_symm_apply _ _
      rw [hGerm r k.U k.x _, hra, hSq aMap ℓk (η.app (op k.V) s),
        hSectionsEval aMap ℓk (η.app (op k.V) s), ht, ht_apply, evalΦ, hπΨ]
      dsimp only [ℓk]
      rw [show (liftId k.V).hom.app (op k.U) ((liftId k.V).inv.app (op k.U) k.lift) = k.lift from
        congrFun (congrArg (fun α => α.app (op k.U)) (liftId k.V).inv_hom_id) k.lift]
    show r.hom ((p.toPresheafFiber k.U k.x W.obj).hom
      ((cotangentPulledBackRingSections ε.geometric (𝟙 W) ℓk) (η.app (op k.V) s))) =
      (e k).hom s
    exact step1
  · intro r' hr'
    apply ξinj r' r
    rw [hξr]
    apply θinj (ξ r') aMap
    rw [hθa]
    change ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      ε.geometric).homEquiv O ST) ((p.skyscraperSheafAdjunction.homEquiv W T) r') = t
    apply ((sheafificationAdjunction _ CommRingCat.{u + 1}).homEquiv _ _).injective
    rw [hζt]
    ext V
    obtain ⟨V⟩ := V
    rename_i s
    erw [← hSheafApply]
    show (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          ε.geometric).homEquiv _ _)
        ((p.skyscraperSheafAdjunction.homEquiv W T) r')).hom.app (op V)
        (η.app (op V) s) = Φfun V s
    apply hExt
    intro U ℓ x
    have hsec := hSectionsEval ((p.skyscraperSheafAdjunction.homEquiv W T) r') ℓ
      (η.app (op V) s)
    rw [← hsec, ← hSq ((p.skyscraperSheafAdjunction.homEquiv W T) r') ℓ (η.app (op V) s),
      ← hGerm r' U x ((cotangentPulledBackRingSections ε.geometric (𝟙 W) ℓ)
        (η.app (op V) s)), evalΦ, hπΨ]
    have hγ : (γ ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩).hom s =
        (p.toPresheafFiber U x W.obj).hom
          ((cotangentPulledBackRingSections ε.geometric (𝟙 W) ℓ)
            (η.app (op V) s)) := by
      show (p.toPresheafFiber U x W.obj).hom
          ((cotangentPulledBackRingSections ε.geometric (𝟙 W)
            ((liftId V).inv.app (op U) ((liftId V).hom.app (op U) ℓ)))
            (η.app (op V) s)) = _
      have hℓ : (liftId V).inv.app (op U) ((liftId V).hom.app (op U) ℓ) = ℓ :=
        congrFun (congrArg (fun α => α.app (op U)) (liftId V).hom_inv_id) ℓ
      rw [hℓ]
    rw [← hγ]
    change ((γ ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩ ≫ r').hom) s =
      (e ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩).hom s
    rw [hr' ⟨U, x, V, (liftId V).hom.app (op U) ℓ⟩]
    rfl

end

end HodgeAtoms.Stack

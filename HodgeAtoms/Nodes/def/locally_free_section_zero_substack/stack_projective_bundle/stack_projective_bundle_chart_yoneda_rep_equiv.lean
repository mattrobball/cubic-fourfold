module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.ConnectedComponents
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square_public.projectiveBundleTestMap_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u


variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

private lemma repDiscreteHom_eq {α : Type u} {a b : α} (f g : Discrete.Hom a b) : f = g := by
  cases f; cases g; rfl

private lemma repFiberHom_injective {G : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {y₁ y₂ : G.obj ⟨op S⟩} {f g : y₁ ⟶ y₂}
    (h : (ι G S).map f = (ι G S).map g) : f = g := by
  have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
  have hf' : f ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y₂ =
      g ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y₂ := by
    change f ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y₂ =
      (g ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫ eqToHom rfl at hf
    simpa only [eqToHom_refl, Category.comp_id] using hf
  have : IsIso ((G.mapId ⟨op S⟩).inv.toNatTrans.app y₂) :=
    ((Cat.Hom.toNatIso (G.mapId ⟨op S⟩)).symm.app y₂).isIso_hom
  exact (cancel_mono ((G.mapId ⟨op S⟩).inv.toNatTrans.app y₂)).mp hf'

private lemma repMap_fiberHom {G H : SchPseudofunctor.{u}} (α : G ⟶ H) {S : Scheme.{u}}
    {y₁ y₂ : G.obj ⟨op S⟩} (f : y₁ ⟶ y₂) :
    (Pseudofunctor.CoGrothendieck.map α).map ((ι G S).map f) =
      (ι H S).map ((α.app ⟨op S⟩).toFunctor.map f) := by
  have hid := Pseudofunctor.CoGrothendieck.Hom.congr
    ((Pseudofunctor.CoGrothendieck.map α).map_id (⟨S, y₂⟩ : ∫ᶜ G))
  have hid' : (α.app ⟨op S⟩).toFunctor.map ((G.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫
      (α.naturality (𝟙 S).op.toLoc).hom.toNatTrans.app y₂ =
      (H.mapId ⟨op S⟩).inv.toNatTrans.app ((α.app ⟨op S⟩).toFunctor.obj y₂) := by
    change (α.app ⟨op S⟩).toFunctor.map ((G.mapId ⟨op S⟩).inv.toNatTrans.app y₂) ≫
        (α.naturality (𝟙 S).op.toLoc).hom.toNatTrans.app y₂ =
        (H.mapId ⟨op S⟩).inv.toNatTrans.app ((α.app ⟨op S⟩).toFunctor.obj y₂) ≫ eqToHom rfl at hid
    simpa using hid
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [map_map_fiber, ι_map_fiber]
  erw [CategoryTheory.Functor.map_comp, Category.assoc, hid', eqToHom_refl, Category.comp_id]
  rfl

private theorem repSecMap_testMap {w' w : Y.X.toSchPseudofunctor.CoGrothendieck} (ψ : w' ⟶ w)
    (s : (stackProjectiveBundleSections hY F hF).obj (op w)) :
    ((stackProjectiveBundleSections hY F hF).map ψ.op s).1 ≫
        projectiveBundleTestMap hY F hF ψ =
      ψ.base ≫ s.1 :=
  (projectiveBundleTestMap_isPullback hY F hF ψ).lift_fst _ _ _

private theorem repChartOf_eq {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    {b : Scheme.{u}ᵒᵖ} :
    ∀ {z₁ z₂ : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor},
      letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory;
      (z₁ ⟶ z₂) →
        stackProjectiveBundleChartPoint Y hY F hF x z₁ =
          stackProjectiveBundleChartPoint Y hY F hF x z₂ := by
  intro z₁ z₂ α
  let β : (⟨b.unop, z₁.fst⟩ :
      ∫ᶜ (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor) ⟶
      ⟨b.unop, z₂.fst⟩ :=
      (ι (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor b.unop).map α.fst
  have hβ : (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).map β ≫
          stackProjectiveBundleChartTestArrow Y hY F hF x z₂ =
      stackProjectiveBundleChartTestArrow Y hY F hF x z₁ := by
    have h1 : (Pseudofunctor.CoGrothendieck.map
          (stackProjectiveBundleProj Y hY F hF).left).map β ≫ (ι Y.X.toSchPseudofunctor b.unop).map z₂.iso.hom =
        (ι Y.X.toSchPseudofunctor b.unop).map z₁.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map x).map
            ((ι (schemeStack T).toSchPseudofunctor b.unop).map α.snd) := by
      dsimp only [β]
      erw [repMap_fiberHom, repMap_fiberHom,
        ← CategoryTheory.Functor.map_comp (ι Y.X.toSchPseudofunctor b.unop),
        ← CategoryTheory.Functor.map_comp (ι Y.X.toSchPseudofunctor b.unop), α.w]
      rfl
    have hsnd : z₁.snd.down.as = z₂.snd.down.as := Discrete.eq_of_hom α.snd
    have h2 : (ι (schemeStack T).toSchPseudofunctor b.unop).map α.snd ≫
        schemeStackHomT b.unop z₂.snd.down.as = schemeStackHomT b.unop z₁.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z₂.snd.down.as = z₁.snd.down.as
        erw [Category.id_comp, hsnd]
      · exact repDiscreteHom_eq _ _
    rw [stackProjectiveBundleChartTestArrow_def, stackProjectiveBundleChartTestArrow_def]
    erw [← schemeStackHomT_def, ← schemeStackHomT_def,
      ← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hsec : stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩ =
      (stackProjectiveBundleSections hY F hF).map
        ((Pseudofunctor.CoGrothendieck.map
          (stackProjectiveBundleProj Y hY F hF).left).map β).op
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩) :=
    stackProjectiveBundleSection_map Y hY F hF β
  have hbase : ((Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).map β).base = 𝟙 b.unop := by
    have h := congrArg Hom.base (repMap_fiberHom
      (stackProjectiveBundleProj Y hY F hF).left α.fst)
    exact h
  have e1 : stackProjectiveBundleChartPoint Y hY F hF x z₁ =
      (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₁) :=
    stackProjectiveBundleChartPoint_def Y hY F hF x z₁
  have e2 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₁) =
      (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β ≫
            stackProjectiveBundleChartTestArrow Y hY F hF x z₂) :=
      congrArg ((stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF ·) hβ.symm
  have e3 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β ≫
            stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
      (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        (projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β) ≫
          projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂)) :=
      congrArg ((stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫ ·)
        ((projectiveBundleTestMap_laws hY F hF).2 _ _)
  have e4 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        (projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β) ≫
          projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂)) =
      ((stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β)) ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) :=
      (Category.assoc _ _ _).symm
  have e5 : ((stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β)) ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
      (((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β).base ≫
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1) ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) := by
      erw [hsec]
      exact congrArg (· ≫ projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂))
        (repSecMap_testMap Y hY F hF _ _)
  have e6 : (((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj Y hY F hF).left).map β).base ≫
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1) ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
      (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) := by
      erw [hbase, Category.id_comp]
      rfl
  have e7 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
      stackProjectiveBundleChartPoint Y hY F hF x z₂ :=
    (stackProjectiveBundleChartPoint_def Y hY F hF x z₂).symm
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))

private def repSourceCat {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :=
  CategoricalPullback.instCategory

private def repTargetCat {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    Category ↥((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :=
  inferInstance

private def repChartFun {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := repSourceCat Y hY F hF x b
    CategoryTheory.ConnectedComponents (CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) →
      ULift.{u + 1} (b.unop ⟶ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle) :=
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := repSourceCat Y hY F hF x b
  Quotient.lift (fun z => ULift.up (stackProjectiveBundleChartPoint Y hY F hF x z)) (by
    intro z₁ z₂ h
    have h' : Relation.ReflTransGen CategoryTheory.Zag z₁ z₂ := h
    induction h' with
    | refl => rfl
    | tail hab hstep ih =>
      simp only [CategoryTheory.Zag] at hstep
      cases hstep with
      | inl h =>
        obtain ⟨f⟩ := h
        exact (ih hab).trans (congrArg ULift.up (repChartOf_eq Y hY F hF x f))
      | inr h =>
        obtain ⟨f⟩ := h
        exact (ih hab).trans (congrArg ULift.up (repChartOf_eq Y hY F hF x f).symm))

private def repPointOf {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    ULift.{u + 1} (b.unop ⟶ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle) →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩ :=
  fun a => ⟨⟨a.down⟩⟩

private noncomputable def repPsi {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := repSourceCat Y hY F hF x b
    letI : Category ↥((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :=
      repTargetCat Y hY F hF x b
    CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor ⥤
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩ :=
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := repSourceCat Y hY F hF x b
  letI : Category ↥((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :=
    repTargetCat Y hY F hF x b
  (CategoryTheory.ConnectedComponents.functorToDiscrete _ (repChartFun Y hY F hF x b)) ⋙
    (Discrete.functor (repPointOf Y hY F hF x b))

private lemma repPsi_obj_eq {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ)
    (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := repSourceCat Y hY F hF x b
    (repPsi Y hY F hF x b).obj z =
      (⟨⟨stackProjectiveBundleChartPoint Y hY F hF x z⟩⟩ :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :=
  rfl

private lemma repPsi_faithful {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
    (repPsi Y hY F hF x b).Faithful := by
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
    (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
  refine ⟨fun {z₁ z₂} α₁ α₂ _ => ?_⟩
  apply CategoricalPullback.hom_ext
  · let β₁ : (⟨b.unop, z₁.fst⟩ :
        ∫ᶜ (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor) ⟶
        ⟨b.unop, z₂.fst⟩ :=
        (ι (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor b.unop).map α₁.fst
    let β₂ : (⟨b.unop, z₁.fst⟩ :
        ∫ᶜ (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor) ⟶
        ⟨b.unop, z₂.fst⟩ :=
        (ι (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor b.unop).map α₂.fst
    have hsnd : α₁.snd = α₂.snd := repDiscreteHom_eq _ _
    have hproj : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₁.fst =
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₂.fst := by
      apply (cancel_mono z₂.iso.hom).mp
      erw [α₁.w, α₂.w, hsnd]
    have hmap : (Pseudofunctor.CoGrothendieck.map
          (stackProjectiveBundleProj Y hY F hF).left).map β₁ =
        (Pseudofunctor.CoGrothendieck.map
          (stackProjectiveBundleProj Y hY F hF).left).map β₂ := by
      dsimp only [β₁, β₂]
      erw [repMap_fiberHom, repMap_fiberHom, hproj]
    have hβ : β₁ = β₂ := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext β₁ β₂ rfl ?_
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · obtain ⟨hbase, hfiber⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 hmap
        simp only [map_map_fiber] at hfiber
        show ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map β₁.fiber =
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map β₂.fiber ≫ 𝟙 _
        erw [Category.comp_id]
        apply (cancel_mono (((stackProjectiveBundleProj Y hY F hF).left.naturality
            β₂.base.op.toLoc).hom.toNatTrans.app z₂.fst)).mp
        exact hfiber.trans (Category.comp_id _)
      · exact repDiscreteHom_eq _ _
    exact repFiberHom_injective hβ
  · exact repDiscreteHom_eq _ _

private lemma repPsi_full {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
    (repPsi Y hY F hF x b).Full := by
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
    (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
  have hchart_base : ∀ {b : Scheme.{u}ᵒᵖ}
      (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor),
      stackProjectiveBundleChartPoint Y hY F hF x z ≫
          (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ =
        z.snd.down.as := by
    intro b z
    have e1 : stackProjectiveBundleChartPoint Y hY F hF x z ≫
          (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ =
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
          (projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z) ≫
            (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ) :=
        (congrArg (· ≫ _) (stackProjectiveBundleChartPoint_def Y hY F hF x z)).trans
          (Category.assoc _ _ _)
    have e2 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
          (projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z) ≫
            (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ) =
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
          ((projectiveBundleTestDual hY F hF
            ((Pseudofunctor.CoGrothendieck.map
              (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z.fst⟩)).obj.projectiveBundleπ ≫
            (stackProjectiveBundleChartTestArrow Y hY F hF x z).base) :=
        congrArg ((stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫ ·)
          (projectiveBundleTestMap_isPullback hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z)).w
    have e3 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
          ((projectiveBundleTestDual hY F hF
            ((Pseudofunctor.CoGrothendieck.map
              (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z.fst⟩)).obj.projectiveBundleπ ≫
            (stackProjectiveBundleChartTestArrow Y hY F hF x z).base) =
        (stackProjectiveBundleChartTestArrow Y hY F hF x z).base := by
        erw [← Category.assoc,
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).2, Category.id_comp]
    have e4 : (stackProjectiveBundleChartTestArrow Y hY F hF x z).base = z.snd.down.as := by
        rw [stackProjectiveBundleChartTestArrow_def]
        erw [categoryStruct_comp_base]
        show 𝟙 b.unop ≫ z.snd.down.as = z.snd.down.as
        exact Category.id_comp _
    exact e1.trans (e2.trans (e3.trans e4))
  refine ⟨fun {z₁ z₂} γ => ?_⟩
  have hq : stackProjectiveBundleChartPoint Y hY F hF x z₁ =
      stackProjectiveBundleChartPoint Y hY F hF x z₂ := by
    have h := γ.eq
    simp only [repPsi_obj_eq] at h
    exact h
  have hf : z₁.snd.down.as = z₂.snd.down.as :=
    (hchart_base z₁).symm.trans ((congrArg
      (· ≫ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ) hq).trans
      (hchart_base z₂))
  have hsnd : z₁.snd = z₂.snd := ULift.ext (Discrete.ext hf)
  let φ_fib : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.obj z₁.fst ⟶
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.obj z₂.fst :=
    z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv
  let φ : (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z₁.fst⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z₂.fst⟩ :=
    (Pseudofunctor.CoGrothendieck.ι Y.toOver.left.toSchPseudofunctor b.unop).map φ_fib
  have hφ_comm : φ ≫ stackProjectiveBundleChartTestArrow Y hY F hF x z₂ =
      stackProjectiveBundleChartTestArrow Y hY F hF x z₁ := by
    have h1 : φ ≫ (ι Y.X.toSchPseudofunctor b.unop).map z₂.iso.hom =
        (ι Y.X.toSchPseudofunctor b.unop).map z₁.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map x).map
            ((ι (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd)) := by
      dsimp only [φ]
      erw [repMap_fiberHom, ← CategoryTheory.Functor.map_comp (ι Y.X.toSchPseudofunctor b.unop),
        ← CategoryTheory.Functor.map_comp (ι Y.X.toSchPseudofunctor b.unop)]
      congr 1
      show (z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv) ≫
            z₂.iso.hom =
          z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : (ι (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd) ≫
        schemeStackHomT b.unop z₂.snd.down.as = schemeStackHomT b.unop z₁.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z₂.snd.down.as = z₁.snd.down.as
        erw [Category.id_comp, hf]
      · exact repDiscreteHom_eq _ _
    rw [stackProjectiveBundleChartTestArrow_def, stackProjectiveBundleChartTestArrow_def]
    erw [← schemeStackHomT_def, ← schemeStackHomT_def,
      ← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hsec : stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩ =
      (stackProjectiveBundleSections hY F hF).map φ.op
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩) := by
    apply Subtype.ext
    apply (projectiveBundleTestMap_isPullback hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₁)).hom_ext
    · have e1 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₁) =
          stackProjectiveBundleChartPoint Y hY F hF x z₂ :=
        (stackProjectiveBundleChartPoint_def Y hY F hF x z₁).symm.trans hq
      have e2 : stackProjectiveBundleChartPoint Y hY F hF x z₂ =
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) :=
        stackProjectiveBundleChartPoint_def Y hY F hF x z₂
      have e3 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
          (((stackProjectiveBundleSections hY F hF).map φ.op
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ) ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) := by
          erw [repSecMap_testMap Y hY F hF φ
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)]
          have hφbase : φ.base = 𝟙 b.unop := rfl
          erw [hφbase, Category.id_comp]
          rfl
      have e4 : (((stackProjectiveBundleSections hY F hF).map φ.op
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ) ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
          ((stackProjectiveBundleSections hY F hF).map φ.op
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF (φ ≫ stackProjectiveBundleChartTestArrow Y hY F hF x z₂) :=
          (Category.assoc _ _ _).trans
            (congrArg (((stackProjectiveBundleSections hY F hF).map φ.op
                (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫ ·)
              ((projectiveBundleTestMap_laws hY F hF).2 φ (stackProjectiveBundleChartTestArrow Y hY F hF x z₂)).symm)
      have e5 : ((stackProjectiveBundleSections hY F hF).map φ.op
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF (φ ≫ stackProjectiveBundleChartTestArrow Y hY F hF x z₂) =
          ((stackProjectiveBundleSections hY F hF).map φ.op
            (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z₁) := by
          erw [hφ_comm]
      exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
    · exact (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₁.fst⟩).2.trans
        (((stackProjectiveBundleSections hY F hF).map φ.op
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z₂.fst⟩)).2).symm
  let α_fst : z₁.fst ⟶ z₂.fst := ⟨φ_fib, Discrete.eqToHom hsec⟩
  have hα_proj : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α_fst =
      φ_fib := rfl
  refine ⟨⟨α_fst, eqToHom hsnd, ?_⟩, repDiscreteHom_eq _ _⟩
  erw [hα_proj]
  show ((z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv) ≫
        z₂.iso.hom) =
      z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma repPsi_essSurj {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
    (repPsi Y hY F hF x b).EssSurj := by
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
    (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
  refine ⟨fun qObj => ?_⟩
  let q : b.unop ⟶ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle :=
    qObj.down.as
  let φq : b.unop ⟶ T := q ≫
    (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ
  let Aq : (Pseudofunctor.CoGrothendieck.map x).obj ⟨b.unop, ⟨⟨φq⟩⟩⟩ ⟶ schemePointObject x :=
    (Pseudofunctor.CoGrothendieck.map x).map (schemeStackHomT b.unop φq)
  have hAq_base : Aq.base = φq := by
    erw [Pseudofunctor.CoGrothendieck.map_map_base, schemeStackHomT_base]
  let sq : b.unop ⟶ (projectiveBundleTestDual hY F hF
      ((Pseudofunctor.CoGrothendieck.map x).obj ⟨b.unop, ⟨⟨φq⟩⟩⟩)).obj.projectiveBundle :=
    (projectiveBundleTestMap_isPullback hY F hF Aq).lift q (𝟙 b.unop) (by
      erw [hAq_base]; exact (Category.id_comp φq).symm)
  have hsq_fst : sq ≫ projectiveBundleTestMap hY F hF Aq = q :=
    (projectiveBundleTestMap_isPullback hY F hF Aq).lift_fst _ _ _
  have hsq_snd : sq ≫ (projectiveBundleTestDual hY F hF
      ((Pseudofunctor.CoGrothendieck.map x).obj ⟨b.unop, ⟨⟨φq⟩⟩⟩)).obj.projectiveBundleπ =
      𝟙 b.unop :=
    (projectiveBundleTestMap_isPullback hY F hF Aq).lift_snd _ _ _
  let secq : (stackProjectiveBundleSections hY F hF).obj
      (op ((Pseudofunctor.CoGrothendieck.map x).obj ⟨b.unop, ⟨⟨φq⟩⟩⟩)) :=
    ⟨sq, hsq_snd⟩
  let pq : ((stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor).obj ⟨b⟩ :=
    ⟨((Pseudofunctor.CoGrothendieck.map x).obj ⟨b.unop, ⟨⟨φq⟩⟩⟩).fiber,
      ULift.up (Discrete.mk secq)⟩
  let z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor :=
    { fst := pq
      snd := ⟨⟨φq⟩⟩
      iso := Iso.refl _ }
  have hA : stackProjectiveBundleChartTestArrow Y hY F hF x z = Aq := by
    rw [stackProjectiveBundleChartTestArrow_def]
    erw [← schemeStackHomT_def]
    show (ι Y.X.toSchPseudofunctor b.unop).map (𝟙 _) ≫ (Pseudofunctor.CoGrothendieck.map x).map
        (schemeStackHomT b.unop φq) = Aq
    erw [CategoryTheory.Functor.map_id]; exact Category.id_comp _
  have hchart1 : stackProjectiveBundleChartPoint Y hY F hF x z =
      sq ≫ projectiveBundleTestMap hY F hF Aq := by
    rw [stackProjectiveBundleChartPoint_def, hA]
    rfl
  have hchart : stackProjectiveBundleChartPoint Y hY F hF x z = q := hchart1.trans hsq_fst
  exact ⟨z, ⟨eqToHom (congrArg
      (fun a : b.unop ⟶ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle =>
        (⟨⟨a⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩))
      hchart),
    eqToHom (congrArg
      (fun a : b.unop ⟶ (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle =>
        (⟨⟨a⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩))
      hchart.symm),
    repDiscreteHom_eq _ _, repDiscreteHom_eq _ _⟩⟩

private lemma repPsi_isEquivalence {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    (b : Scheme.{u}ᵒᵖ) :
    letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
    (repPsi Y hY F hF x b).IsEquivalence := by
  letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
    (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
  have := repPsi_faithful Y hY F hF x b
  have := repPsi_full Y hY F hF x b
  have := repPsi_essSurj Y hY F hF x b
  exact {}


/-- There is a functor from the points over each test scheme of the scheme projective
bundle of the dual native test module at the Yoneda test object of `x` to the
categorical pullback of the stack projective-bundle projection and of `x`, and it
is an equivalence on every test scheme. -/
@[blueprint "stack_projective_bundle_chart_yoneda_rep_equiv"]
theorem stack_projective_bundle_chart_yoneda_rep_equiv {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    ∃ (equiv : ∀ b : Scheme.{u}ᵒᵖ,
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor),
      ∀ b : Scheme.{u}ᵒᵖ,
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (equiv b).IsEquivalence := by
  intro X E xObj tObj
  exact ⟨fun b => @CategoryTheory.Functor.inv _ CategoricalPullback.instCategory _ _
      (repPsi Y hY F hF x b) (repPsi_isEquivalence Y hY F hF x b), fun b => by
      letI : Category (CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
          (x.app ⟨b⟩).toFunctor) := CategoricalPullback.instCategory
      haveI : (repPsi Y hY F hF x b).IsEquivalence := repPsi_isEquivalence Y hY F hF x b
      dsimp only
      exact CategoryTheory.Functor.isEquivalence_inv (repPsi Y hY F hF x b)⟩

end HodgeAtoms.Stack

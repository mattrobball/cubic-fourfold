module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square_public.projectiveBundleTestMap_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_unit_formula

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u


variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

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
    (Pseudofunctor.CoGrothendieck.ι
      (stackProjectiveBundleStack Y hY F hF).toOver.left.toSchPseudofunctor b.unop).map α.fst
  have hβ : (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).map β ≫
          stackProjectiveBundleChartTestArrow Y hY F hF x z₂ =
      stackProjectiveBundleChartTestArrow Y hY F hF x z₁ := by
    have h1 : (Pseudofunctor.CoGrothendieck.map
          (stackProjectiveBundleProj Y hY F hF).left).map β ≫
          (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map z₂.iso.hom =
        (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map z₁.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map x).map
            ((Pseudofunctor.CoGrothendieck.ι
              (schemeStack T).toSchPseudofunctor b.unop).map α.snd) := by
      dsimp only [β]
      erw [cgMap_ι_map, cgMap_ι_map, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, α.w]
      rfl
    have hsnd : z₁.snd.down.as = z₂.snd.down.as := Discrete.eq_of_hom α.snd
    have h2 : (Pseudofunctor.CoGrothendieck.ι
          (schemeStack T).toSchPseudofunctor b.unop).map α.snd ≫
            schemeStackHomT b.unop z₂.snd.down.as =
        schemeStackHomT b.unop z₁.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z₂.snd.down.as = z₁.snd.down.as
        erw [Category.id_comp, hsnd]
      · exact CategoryTheory.Discrete.hom_eq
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
    have h := congrArg Hom.base (cgMap_ι_map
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

/-- The concrete comparison functor from points of the scheme projective bundle of the
dual native test module at the Yoneda test object of `x` to the categorical pullback of
the stack projective-bundle projection and of `x`: a point `pt` goes to the pullback
object whose second component is the point corresponding to `pt` composed with the
scheme projective-bundle projection, whose first component consists of the `x`-object
at that point together with the section lifting `pt` along the cartesian square for
the associating test arrow, and whose structural isomorphism is the identity. -/
@[blueprint "stack_projective_bundle_chart_concrete_functor"]
def stackProjectiveBundleChartConcreteFunctor {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) (b : Scheme.{u}ᵒᵖ) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩ ⥤
      Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor := by
  intro X E xObj tObj
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  refine ULift.downFunctor ⋙ CategoryTheory.Discrete.functor (fun pt => ?_)
  let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
    (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
      (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
  let xb : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
  let ap : (⟨b.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
    { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
      fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
  let sp : (stackProjectiveBundleSections hY F hF).obj (op ⟨b.unop, xb⟩) :=
    ⟨(projectiveBundleTestMap_isPullback hY F hF ap).lift pt (𝟙 b.unop)
        (Category.id_comp _).symm,
      (projectiveBundleTestMap_isPullback hY F hF ap).lift_snd pt (𝟙 b.unop) _⟩
  exact ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩

/-- The object formula for the concrete comparison functor: at a point `p` it is the
pullback object built from the section lifting `p` along the cartesian square for the
associating test arrow, with second component `p` composed with the bundle projection
and identity structural isomorphism. -/
@[blueprint "stack_projective_bundle_chart_concrete_functor_obj"]
theorem stackProjectiveBundleChartConcreteFunctor_obj {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
      let pt : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
        CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
      let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
        (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
          (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
      let xb : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
      let ap : (⟨b.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
        { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
          fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
      let sp : (stackProjectiveBundleSections hY F hF).obj (op ⟨b.unop, xb⟩) :=
        ⟨(projectiveBundleTestMap_isPullback hY F hF ap).lift pt (𝟙 b.unop)
            (Category.id_comp _).symm,
          (projectiveBundleTestMap_isPullback hY F hF ap).lift_snd pt (𝟙 b.unop) _⟩
      letI : CategoryTheory.Category (Limits.CategoricalPullback
          ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
          (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
      (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p =
        ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩ := by
  intro X E xObj tObj b p
  rfl

private lemma repTObj_eq {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    (⟨T, (CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1}
      Y.X.toSchPseudofunctor T).functor.obj x⟩ :
      Y.X.toSchPseudofunctor.CoGrothendieck) = schemePointObject x := rfl

/-- The cartesian square for the associating test arrow of a point `p` of the scheme
projective bundle is the square defining the section in the concrete comparison:
`repAOf` of the concrete object at `p` is the associating test arrow `ap`. -/
private lemma repAOf_concrete {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) {b : Scheme.{u}ᵒᵖ}
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    let pt : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
    let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
        (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
    let ap : (⟨b.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    stackProjectiveBundleChartTestArrow Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p) = ap := by
  intro X E xObj tObj pt sndObj xb ap
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  rw [stackProjectiveBundleChartTestArrow_def]
  show (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map (𝟙 xb) ≫
      (Pseudofunctor.CoGrothendieck.map x).map
        (⟨sndObj.down.as, eqToHom (ULift.ext (Discrete.ext
            (Category.comp_id sndObj.down.as).symm))⟩ :
          (⟨b.unop, sndObj⟩ : ∫ᶜ (schemeStack T).toSchPseudofunctor) ⟶ ⟨T, ⟨⟨𝟙 T⟩⟩⟩) = ap
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  change _ = ap.fiber ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.comp_id]
  have hapfib : ap.fiber =
      ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj := rfl
  have hunit : ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj =
      (x.app ⟨b⟩).toFunctor.map
        (eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T sndObj)) ≫
        (x.naturality ((Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj T) b) sndObj).op.toLoc).hom.toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1}
            (P := yoneda.obj T) (op T)).symm (𝟙 T)) :=
    stackProjectiveBundleYonedaUnitFormula Y x sndObj
  rw [hapfib, hunit, Pseudofunctor.CoGrothendieck.map_map_fiber]
  dsimp only
  rfl

private lemma repChartOf_base {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    {b : Scheme.{u}ᵒᵖ}
    (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :
    stackProjectiveBundleChartPoint Y hY F hF x z ≫
        (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundleπ =
      z.snd.down.as := by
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

private lemma repChartOf_concrete {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) {b : Scheme.{u}ᵒᵖ}
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF (schemePointObject x)).obj.projectiveBundle)).obj ⟨b⟩) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    let pt : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
    let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
        (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
    let ap : (⟨b.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
    let sp : (stackProjectiveBundleSections hY F hF).obj (op ⟨b.unop, xb⟩) :=
      ⟨(projectiveBundleTestMap_isPullback hY F hF ap).lift pt (𝟙 b.unop)
          (Category.id_comp _).symm,
        (projectiveBundleTestMap_isPullback hY F hF ap).lift_snd pt (𝟙 b.unop) _⟩
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    stackProjectiveBundleChartPoint Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p) = pt := by
  intro X E xObj tObj pt sndObj xb ap sp
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  have hap : stackProjectiveBundleChartTestArrow Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p) = ap :=
    repAOf_concrete Y hY F hF x p
  rw [stackProjectiveBundleChartPoint_def]
  simp only [stackProjectiveBundleSection]
  show sp.1 ≫ projectiveBundleTestMap hY F hF
      (stackProjectiveBundleChartTestArrow Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p)) = pt
  rw [hap]
  exact (projectiveBundleTestMap_isPullback hY F hF ap).lift_fst pt (𝟙 b.unop) _

private lemma concrete_faithful {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) (b : Scheme.{u}ᵒᵖ) :
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).Faithful := by
  exact @CategoryTheory.Functor.Faithful.mk _ _ _ CategoryTheory.Limits.CategoricalPullback.instCategory _
    (fun {p q} f g _ => CategoryTheory.Discrete.hom_eq)

private lemma concrete_full {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) (b : Scheme.{u}ᵒᵖ) :
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).Full := by
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  refine ⟨fun {p q} α => ?_⟩
  have hchart : stackProjectiveBundleChartPoint Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p) =
      stackProjectiveBundleChartPoint Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj q) :=
    repChartOf_eq Y hY F hF x α
  have hp : stackProjectiveBundleChartPoint Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p) =
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF
          (schemePointObject x)).obj.projectiveBundle) b p :=
    repChartOf_concrete Y hY F hF x p
  have hq : stackProjectiveBundleChartPoint Y hY F hF x
        ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj q) =
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF
          (schemePointObject x)).obj.projectiveBundle) b q :=
    repChartOf_concrete Y hY F hF x q
  have hpt : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF
          (schemePointObject x)).obj.projectiveBundle) b p =
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF
          (schemePointObject x)).obj.projectiveBundle) b q :=
    hp.symm.trans (hchart.trans hq)
  have hpq : p = q := ULift.ext (Discrete.ext hpt)
  subst hpq
  refine ⟨𝟙 p, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  refine Eq.symm ?_
  apply Limits.CategoricalPullback.hom_ext
  · show α.fst = 𝟙 _
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · have hsnd : α.snd =
          𝟙 ((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p).snd :=
        CategoryTheory.Discrete.hom_eq
      have hw := α.w
      rw [hsnd, CategoryTheory.Functor.map_id] at hw
      have hmap : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map
          α.fst = α.fst.base := rfl
      rw [hmap] at hw
      change α.fst.base ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ at hw
      have hbase : α.fst.base =
          𝟙 (((stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj p).fst).base := by
        simpa using hw
      exact hbase
    · exact CategoryTheory.Discrete.hom_eq
  · exact CategoryTheory.Discrete.hom_eq

private lemma repPullbackIsoOfFstHom {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) {b : Scheme.{u}ᵒᵖ}
    {z₁ z₂ : CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor}
    (hsnd : z₁.snd = z₂.snd) (α₁ : z₁.fst ⟶ z₂.fst) (α₂ : z₂.fst ⟶ z₁.fst)
    (hα₁ : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₁ =
      z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv)
    (hα₂ : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₂ =
      z₂.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm) ≫ z₁.iso.inv) :
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    Nonempty (z₁ ≅ z₂) := by
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  have hb₁ : α₁.base =
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₁ := rfl
  have hb₂ : α₂.base =
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₂ := rfl
  have hcomp₁ : α₁ ≫ α₂ = 𝟙 z₁.fst := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show α₁.base ≫ α₂.base = 𝟙 _
      rw [hb₁, hb₂, hα₁, hα₂]
      erw [Category.assoc, Category.assoc,
        ← Category.assoc z₂.iso.inv z₂.iso.hom
          ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm) ≫ z₁.iso.inv),
        Iso.inv_hom_id, Category.id_comp,
        ← Category.assoc ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd))
          ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)) z₁.iso.inv,
        ← CategoryTheory.Functor.map_comp, eqToHom_trans,
        show hsnd.trans hsnd.symm = rfl from proof_irrel _ _, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
      rfl
    · exact CategoryTheory.Discrete.hom_eq
  have hcomp₂ : α₂ ≫ α₁ = 𝟙 z₂.fst := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · show α₂.base ≫ α₁.base = 𝟙 _
      rw [hb₂, hb₁, hα₂, hα₁]
      erw [Category.assoc, Category.assoc,
        ← Category.assoc z₁.iso.inv z₁.iso.hom
          ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv),
        Iso.inv_hom_id, Category.id_comp,
        ← Category.assoc ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm))
          ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd)) z₂.iso.inv,
        ← CategoryTheory.Functor.map_comp, eqToHom_trans,
        show hsnd.symm.trans hsnd = rfl from proof_irrel _ _, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
      rfl
    · exact CategoryTheory.Discrete.hom_eq
  have hw₁ : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor.map α₁ ≫
        z₂.iso.hom =
      z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) := by
    rw [hα₁]
    show (z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z₂.iso.inv) ≫
        z₂.iso.hom =
      z₁.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨Limits.CategoricalPullback.mkIso ⟨α₁, α₂, hcomp₁, hcomp₂⟩ (eqToIso hsnd) hw₁⟩

private lemma concrete_essSurj {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) (b : Scheme.{u}ᵒᵖ) :
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).EssSurj := by
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  refine ⟨fun z => ?_⟩
  let ptz := stackProjectiveBundleChartPoint Y hY F hF x z
  let pz := (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
    (P := yoneda.obj (projectiveBundleTestDual hY F hF
      (schemePointObject x)).obj.projectiveBundle) b).symm ptz
  let concpz : Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor :=
    (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).obj pz
  have hsnd : concpz.snd = z.snd :=
    ULift.ext (Discrete.ext (repChartOf_base Y hY F hF x z))
  let φ_fib := concpz.iso.hom ≫
    (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫ z.iso.inv
  let φ : (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, concpz.fst⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z.fst⟩ :=
    (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map φ_fib
  have hφ_comm : φ ≫ stackProjectiveBundleChartTestArrow Y hY F hF x z =
      stackProjectiveBundleChartTestArrow Y hY F hF x concpz := by
    have h1 : φ ≫ (Pseudofunctor.CoGrothendieck.ι
          Y.X.toSchPseudofunctor b.unop).map z.iso.hom =
        (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map
          concpz.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map x).map
            ((Pseudofunctor.CoGrothendieck.ι
              (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd)) := by
      dsimp only [φ]
      erw [cgMap_ι_map, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]
      congr 1
      dsimp only [φ_fib]
      show (concpz.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫
            z.iso.inv) ≫ z.iso.hom =
          concpz.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd)
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : (Pseudofunctor.CoGrothendieck.ι
          (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd) ≫
          schemeStackHomT b.unop z.snd.down.as =
        schemeStackHomT b.unop concpz.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ z.snd.down.as = concpz.snd.down.as
        erw [Category.id_comp]
        exact (congrArg (fun s => s.down.as) hsnd).symm
      · exact CategoryTheory.Discrete.hom_eq
    rw [stackProjectiveBundleChartTestArrow_def,
      stackProjectiveBundleChartTestArrow_def]
    erw [← schemeStackHomT_def, ← schemeStackHomT_def,
      ← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hsec : stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩ =
      (stackProjectiveBundleSections hY F hF).map φ.op
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩) := by
    apply Subtype.ext
    apply (projectiveBundleTestMap_isPullback hY F hF
      (stackProjectiveBundleChartTestArrow Y hY F hF x concpz)).hom_ext
    · have e1 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) = ptz :=
        (stackProjectiveBundleChartPoint_def Y hY F hF x concpz).symm.trans
          (repChartOf_concrete Y hY F hF x pz)
      have e2 : ptz =
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) :=
        stackProjectiveBundleChartPoint_def Y hY F hF x z
      have e3 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) =
          (((stackProjectiveBundleSections hY F hF).map φ.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ) ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) := by
        erw [repSecMap_testMap Y hY F hF φ
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩)]
        have hφbase : φ.base = 𝟙 b.unop := rfl
        erw [hφbase, Category.id_comp]
        rfl
      have e4 : (((stackProjectiveBundleSections hY F hF).map φ.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ) ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) =
          ((stackProjectiveBundleSections hY F hF).map φ.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) := by
        erw [Category.assoc, ← (projectiveBundleTestMap_laws hY F hF).2 φ
          (stackProjectiveBundleChartTestArrow Y hY F hF x z), hφ_comm]
      exact e1.trans (e2.trans (e3.trans e4))
    · exact (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩).2.trans
        (((stackProjectiveBundleSections hY F hF).map φ.op
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩)).2).symm
  let φ_fib_inv := z.iso.hom ≫
    (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm) ≫ concpz.iso.inv
  let φ_inv : (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, z.fst⟩ ⟶
      (Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj Y hY F hF).left).obj ⟨b.unop, concpz.fst⟩ :=
    (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map φ_fib_inv
  have hφinv_comm : φ_inv ≫ stackProjectiveBundleChartTestArrow Y hY F hF x concpz =
      stackProjectiveBundleChartTestArrow Y hY F hF x z := by
    have h1 : φ_inv ≫ (Pseudofunctor.CoGrothendieck.ι
          Y.X.toSchPseudofunctor b.unop).map concpz.iso.hom =
        (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor b.unop).map
          z.iso.hom ≫
          (Pseudofunctor.CoGrothendieck.map x).map
            ((Pseudofunctor.CoGrothendieck.ι
              (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd.symm)) := by
      dsimp only [φ_inv]
      erw [cgMap_ι_map, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]
      congr 1
      dsimp only [φ_fib_inv]
      show (z.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm) ≫
            concpz.iso.inv) ≫ concpz.iso.hom =
          z.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd.symm)
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : (Pseudofunctor.CoGrothendieck.ι
          (schemeStack T).toSchPseudofunctor b.unop).map (eqToHom hsnd.symm) ≫
          schemeStackHomT b.unop concpz.snd.down.as =
        schemeStackHomT b.unop z.snd.down.as := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · erw [categoryStruct_comp_base, schemeStackHomT_base, schemeStackHomT_base]
        change 𝟙 b.unop ≫ concpz.snd.down.as = z.snd.down.as
        erw [Category.id_comp]
        exact congrArg (fun s => s.down.as) hsnd
      · exact CategoryTheory.Discrete.hom_eq
    rw [stackProjectiveBundleChartTestArrow_def,
      stackProjectiveBundleChartTestArrow_def]
    erw [← schemeStackHomT_def, ← schemeStackHomT_def,
      ← Category.assoc, h1, Category.assoc, ← CategoryTheory.Functor.map_comp, h2]
    rfl
  have hsec_inv : stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩ =
      (stackProjectiveBundleSections hY F hF).map φ_inv.op
        (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩) := by
    apply Subtype.ext
    apply (projectiveBundleTestMap_isPullback hY F hF
      (stackProjectiveBundleChartTestArrow Y hY F hF x z)).hom_ext
    · have e1 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) = ptz :=
        (stackProjectiveBundleChartPoint_def Y hY F hF x z).symm
      have e2 : ptz =
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) :=
        (repChartOf_concrete Y hY F hF x pz).symm.trans
          (stackProjectiveBundleChartPoint_def Y hY F hF x concpz)
      have e3 : (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) =
          (((stackProjectiveBundleSections hY F hF).map φ_inv.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ_inv) ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) := by
        erw [repSecMap_testMap Y hY F hF φ_inv
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩)]
        have hφbase : φ_inv.base = 𝟙 b.unop := rfl
        erw [hφbase, Category.id_comp]
        rfl
      have e4 : (((stackProjectiveBundleSections hY F hF).map φ_inv.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF φ_inv) ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x concpz) =
          ((stackProjectiveBundleSections hY F hF).map φ_inv.op
              (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩)).1 ≫
            projectiveBundleTestMap hY F hF
              (stackProjectiveBundleChartTestArrow Y hY F hF x z) := by
        erw [Category.assoc, ← (projectiveBundleTestMap_laws hY F hF).2 φ_inv
          (stackProjectiveBundleChartTestArrow Y hY F hF x concpz), hφinv_comm]
      exact e1.trans (e2.trans (e3.trans e4))
    · exact (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).2.trans
        (((stackProjectiveBundleSections hY F hF).map φ_inv.op
          (stackProjectiveBundleSection Y hY F hF ⟨b.unop, concpz.fst⟩)).2).symm
  let α_fst : concpz.fst ⟶ z.fst := ⟨φ_fib, Discrete.eqToHom hsec⟩
  let α_fst_inv : z.fst ⟶ concpz.fst := ⟨φ_fib_inv, Discrete.eqToHom hsec_inv⟩
  exact ⟨pz, repPullbackIsoOfFstHom Y hY F hF x hsnd α_fst α_fst_inv rfl rfl⟩

/-- The concrete comparison functor is an equivalence on every test scheme: this is
`stack_projective_bundle_chart_yoneda_rep_equiv` for the concrete functor, proved
from its fullness, faithfulness and essential surjectivity. -/
@[blueprint "stack_projective_bundle_chart_concrete_functor_is_equivalence"]
theorem stackProjectiveBundleChartConcreteFunctor_isEquivalence {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) (b : Scheme.{u}ᵒᵖ) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).IsEquivalence := by
  intro X E xObj tObj
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  haveI : (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).Full :=
    concrete_full Y hY F hF x b
  haveI : (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).Faithful :=
    concrete_faithful Y hY F hF x b
  haveI : (stackProjectiveBundleChartConcreteFunctor Y hY F hF x b).EssSurj :=
    concrete_essSurj Y hY F hF x b
  exact {}


end HodgeAtoms.Stack

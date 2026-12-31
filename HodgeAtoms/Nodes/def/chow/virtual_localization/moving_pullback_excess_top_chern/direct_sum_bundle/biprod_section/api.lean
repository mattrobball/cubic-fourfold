module

public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibres_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Direct-sum vector bundle projections, zero embedding, and 2-Cartesian squares

Given two Cartesian finite locally free modules `E₁` (rank `r₁`) and `E₂` (rank `s`) on a
separated finite-type Deligne–Mumford stack `M` over `B`, and total-space packages `V₁`,
`VN`, `VS` for `E₁`, `E₂`, and `E₁ ⊕ E₂`, constructs:
1. the projections `pr₁ : W → V`, `pr₂ : W → U` and the zero-section embedding `zero : V → W`;
2. the compatibility 2-isomorphisms `pr₁ ≫ π ≅ πW`, `pr₂ ≫ πU ≅ πW`, `zero ≫ pr₁ ≅ 𝟙 V`,
   `zero ≫ pr₂ ≅ π ≫ VN.zero`;
3. the 2-Cartesian square `W ≃ V ×_M U` (`IsTwoCartesian pr₁.left pr₂.left π.left πU.left`);
4. the 2-Cartesian square `V ≃ M ×_U W` (`IsTwoCartesian π.left zero.left s₀.left pr₂.left`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false


def biprodSectionFst {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X) :
    ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat) ⟶
      ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat) :=
  Functor.whiskerRight
    ((PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_biprod_fst E₁ E₂).val)
    (CategoryTheory.forget AddCommGrpCat)

def biprodSectionSnd {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X) :
    ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat) ⟶
      ((bundleSectionSheaf X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat) :=
  Functor.whiskerRight
    ((PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_biprod_snd E₁ E₂).val)
    (CategoryTheory.forget AddCommGrpCat)

def biprodSectionInlApp {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y →
      ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat).obj y :=
  fun s₁ =>
    ((E₁.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) ≫
      ((Scheme.Modules.pullbackId y.unop.base).hom.app (E₁.pullback y.unop).obj).val.app (op ⊤) ≫
      ((biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤))) s₁

def biprodSectionInrApp {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    ((bundleSectionSheaf X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y →
      ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat).obj y :=
  fun s₂ =>
    ((E₂.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) ≫
      ((Scheme.Modules.pullbackId y.unop.base).hom.app (E₂.pullback y.unop).obj).val.app (op ⊤) ≫
      ((biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤))) s₂

lemma moduleApply_eq_self {R : Type*} [Ring R] {A M : ModuleCat R}
    (f : A ⟶ M) (g : M ⟶ A) (h : f ≫ g = 𝟙 A) (x : A) : g (f x) = x := by
  rw [← ModuleCat.comp_apply, h]
  rfl

lemma moduleApply_eq_zero {R : Type*} [Ring R] {A M N : ModuleCat R}
    (f : A ⟶ M) (g : M ⟶ N) (h : f ≫ g = 0) (x : A) : g (f x) = 0 := by
  rw [← ModuleCat.comp_apply, h]
  rfl

lemma moduleApply_cancel {R : Type*} [Ring R] {S M C A N : ModuleCat R}
    (p : S ⟶ M) (e' : M ⟶ C) (d' : C ⟶ A) (d : A ⟶ C) (e : C ⟶ M) (i : M ⟶ N)
    (h : (e' ≫ d') ≫ (d ≫ e) = 𝟙 M) (x : S) :
    (d ≫ e ≫ i) ((p ≫ e' ≫ d') x) = (p ≫ i) x := by
  have hc : (p ≫ e' ≫ d') ≫ (d ≫ e ≫ i) = p ≫ i :=
    calc (p ≫ e' ≫ d') ≫ (d ≫ e ≫ i) = p ≫ ((e' ≫ d') ≫ (d ≫ e)) ≫ i := by
          simp only [Category.assoc]
      _ = p ≫ i := by rw [h, Category.id_comp]
  rw [← ModuleCat.comp_apply, hc]

lemma comp_retraction {C : Type*} [Category C] {a b c m : C}
    (d : a ⟶ b) (e : b ⟶ c) (i : c ⟶ m) (p : m ⟶ c) (e' : c ⟶ b) (d' : b ⟶ a)
    (hd : d ≫ d' = 𝟙 a) (he : e ≫ e' = 𝟙 b) (hi : i ≫ p = 𝟙 c) :
    (d ≫ e ≫ i) ≫ (p ≫ e' ≫ d') = 𝟙 a := by
  simp only [Category.assoc]
  rw [reassoc_of% hi, reassoc_of% he, hd]

lemma comp_orthogonal {C : Type*} [Category C] [Preadditive C] {a b c m n k l : C}
    (d : a ⟶ b) (e : b ⟶ c) (i : c ⟶ m) (p : m ⟶ n) (e' : n ⟶ k) (d' : k ⟶ l)
    (hi : i ≫ p = 0) : (d ≫ e ≫ i) ≫ (p ≫ e' ≫ d') = 0 := by
  simp only [Category.assoc]
  rw [reassoc_of% hi, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]

lemma comp_cancel_pair {C : Type*} [Category C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (g' : c ⟶ b) (f' : b ⟶ a)
    (hg : g ≫ g' = 𝟙 b) (hf : f ≫ f' = 𝟙 a) : (f ≫ g) ≫ (g' ≫ f') = 𝟙 a := by
  rw [Category.assoc, reassoc_of% hg, hf]

lemma biprodSection_fst_inl {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₁ : ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y) :
    (biprodSectionFst E₁ E₂).app y (biprodSectionInlApp E₁ E₂ y s₁) = s₁ := by
  have h1 :
      ((biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((biprod.fst : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₁.pullback y.unop).hom.val.app
        (op ⊤)) = 𝟙 _ := by
    have hb : (biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop) ≫
        biprod.fst = 𝟙 _ := biprod.inl_fst
    exact congrArg (fun φ => φ.hom.val.app (op ⊤)) hb
  have h2 :
      (((Scheme.Modules.pullbackId y.unop.base).hom.app (E₁.pullback y.unop).obj).val.app (op ⊤)) ≫
      (((Scheme.Modules.pullbackId y.unop.base).inv.app (E₁.pullback y.unop).obj).val.app (op ⊤)) =
        𝟙 _ :=
    congrArg (fun φ => φ.val.app (op ⊤))
      ((Scheme.Modules.pullbackId y.unop.base).hom_inv_id_app (E₁.pullback y.unop).obj)
  have h3 :
      ((E₁.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop)))) ≫
      ((E₁.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) = 𝟙 _ := by
    have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 y.unop))))
      (E₁.pullbackIso y.unop).hom_inv_id
    exact h
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_fst_app E₁ E₂ y)) _).trans ?_
  exact moduleApply_eq_self _ _ (comp_retraction _ _ _ _ _ _ h3 h2 h1) s₁

lemma biprodSection_snd_inl {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₁ : ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y) :
    (biprodSectionSnd E₁ E₂).app y (biprodSectionInlApp E₁ E₂ y s₁) =
      (0 : (bundleSectionSheaf X E₂).obj.obj y) := by
  have h1 :
      ((biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((biprod.snd : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₂.pullback y.unop).hom.val.app
        (op ⊤)) = 0 := by
    have hb : (biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop) ≫
        biprod.snd = 0 := biprod.inl_snd
    exact congrArg (fun φ => φ.hom.val.app (op ⊤)) hb
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_snd_app E₁ E₂ y)) _).trans ?_
  exact moduleApply_eq_zero _ _ (comp_orthogonal _ _ _ _ _ _ h1) s₁

lemma biprodSection_fst_inr {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₂ : ((bundleSectionSheaf X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y) :
    (biprodSectionFst E₁ E₂).app y (biprodSectionInrApp E₁ E₂ y s₂) =
      (0 : (bundleSectionSheaf X E₁).obj.obj y) := by
  have h1 :
      ((biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((biprod.fst : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₁.pullback y.unop).hom.val.app
        (op ⊤)) = 0 := by
    have hb : (biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop) ≫
        biprod.fst = 0 := biprod.inr_fst
    exact congrArg (fun φ => φ.hom.val.app (op ⊤)) hb
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_fst_app E₁ E₂ y)) _).trans ?_
  exact moduleApply_eq_zero _ _ (comp_orthogonal _ _ _ _ _ _ h1) s₂

lemma biprodSection_snd_inr {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₂ : ((bundleSectionSheaf X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y) :
    (biprodSectionSnd E₁ E₂).app y (biprodSectionInrApp E₁ E₂ y s₂) = s₂ := by
  have h1 :
      ((biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
        (op ⊤)) ≫
      ((biprod.snd : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₂.pullback y.unop).hom.val.app
        (op ⊤)) = 𝟙 _ := by
    have hb : (biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop) ≫
        biprod.snd = 𝟙 _ := biprod.inr_snd
    exact congrArg (fun φ => φ.hom.val.app (op ⊤)) hb
  have h2 :
      (((Scheme.Modules.pullbackId y.unop.base).hom.app (E₂.pullback y.unop).obj).val.app (op ⊤)) ≫
      (((Scheme.Modules.pullbackId y.unop.base).inv.app (E₂.pullback y.unop).obj).val.app (op ⊤)) =
        𝟙 _ :=
    congrArg (fun φ => φ.val.app (op ⊤))
      ((Scheme.Modules.pullbackId y.unop.base).hom_inv_id_app (E₂.pullback y.unop).obj)
  have h3 :
      ((E₂.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop)))) ≫
      ((E₂.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) = 𝟙 _ := by
    have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 y.unop))))
      (E₂.pullbackIso y.unop).hom_inv_id
    exact h
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_snd_app E₁ E₂ y)) _).trans ?_
  exact moduleApply_eq_self _ _ (comp_retraction _ _ _ _ _ _ h3 h2 h1) s₂

lemma biprodSection_total {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s : (bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj.obj y) :
    biprodSectionInlApp E₁ E₂ y ((biprodSectionFst E₁ E₂).app y s) +
      biprodSectionInrApp E₁ E₂ y ((biprodSectionSnd E₁ E₂).app y s) = s := by
  have h1 :
      (((Scheme.Modules.pullbackId y.unop.base).inv.app (E₁.pullback y.unop).obj).val.app (op ⊤) ≫
        (E₁.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) ≫
      ((E₁.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) ≫
        ((Scheme.Modules.pullbackId y.unop.base).hom.app (E₁.pullback y.unop).obj).val.app
          (op ⊤)) = 𝟙 _ := by
    have hg : (E₁.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop))) ≫
        (E₁.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) = 𝟙 _ := by
      have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 y.unop))))
        (E₁.pullbackIso y.unop).inv_hom_id
      exact h
    have hf : ((Scheme.Modules.pullbackId y.unop.base).inv.app
          (E₁.pullback y.unop).obj).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId y.unop.base).hom.app
          (E₁.pullback y.unop).obj).val.app (op ⊤) = 𝟙 _ :=
      congrArg (fun φ => φ.val.app (op ⊤))
        ((Scheme.Modules.pullbackId y.unop.base).inv_hom_id_app (E₁.pullback y.unop).obj)
    exact comp_cancel_pair _ _ _ _ hg hf
  have h2 :
      (((Scheme.Modules.pullbackId y.unop.base).inv.app (E₂.pullback y.unop).obj).val.app (op ⊤) ≫
        (E₂.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) ≫
      ((E₂.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) ≫
        ((Scheme.Modules.pullbackId y.unop.base).hom.app (E₂.pullback y.unop).obj).val.app
          (op ⊤)) = 𝟙 _ := by
    have hg : (E₂.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop))) ≫
        (E₂.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))) = 𝟙 _ := by
      have h := congrArg (fun φ => φ.app (op (Over.mk (𝟙 y.unop))))
        (E₂.pullbackIso y.unop).inv_hom_id
      exact h
    have hf : ((Scheme.Modules.pullbackId y.unop.base).inv.app
          (E₂.pullback y.unop).obj).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId y.unop.base).hom.app
          (E₂.pullback y.unop).obj).val.app (op ⊤) = 𝟙 _ :=
      congrArg (fun φ => φ.val.app (op ⊤))
        ((Scheme.Modules.pullbackId y.unop.base).inv_hom_id_app (E₂.pullback y.unop).obj)
    exact comp_cancel_pair _ _ _ _ hg hf
  have htot :
      ((biprod.fst : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₁.pullback y.unop).hom.val.app
          (op ⊤) ≫
        (biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
          (op ⊤)) +
      ((biprod.snd : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₂.pullback y.unop).hom.val.app
          (op ⊤) ≫
        (biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
          (op ⊤)) = 𝟙 _ := by
    have hb : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
        E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop) =
        𝟙 _ := biprod.total
    exact congrArg (fun φ => φ.hom.val.app (op ⊤)) hb
  have hA : biprodSectionInlApp E₁ E₂ y ((biprodSectionFst E₁ E₂).app y s) =
      (((biprod.fst : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₁.pullback y.unop).hom.val.app
          (op ⊤)) ≫
        ((biprod.inl : E₁.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
          (op ⊤))) s := by
    refine (congrArg (biprodSectionInlApp E₁ E₂ y) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_fst_app E₁ E₂ y)) s)).trans ?_
    exact moduleApply_cancel _ _ _ _ _ _ h1 s
  have hB : biprodSectionInrApp E₁ E₂ y ((biprodSectionSnd E₁ E₂).app y s) =
      (((biprod.snd : E₁.pullback y.unop ⊞ E₂.pullback y.unop ⟶ E₂.pullback y.unop).hom.val.app
          (op ⊤)) ≫
        ((biprod.inr : E₂.pullback y.unop ⟶ E₁.pullback y.unop ⊞ E₂.pullback y.unop).hom.val.app
          (op ⊤))) s := by
    refine (congrArg (biprodSectionInrApp E₁ E₂ y) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (stackFiniteLocallyFree_biprod_snd_app E₁ E₂ y)) s)).trans ?_
    exact moduleApply_cancel _ _ _ _ _ _ h2 s
  rw [hA, hB]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom htot) s

lemma biprodSection_ext {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    {s t : ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat).obj y}
    (h1 : (biprodSectionFst E₁ E₂).app y s = (biprodSectionFst E₁ E₂).app y t)
    (h2 : (biprodSectionSnd E₁ E₂).app y s = (biprodSectionSnd E₁ E₂).app y t) :
    s = t := by
  rw [← biprodSection_total E₁ E₂ y s, ← biprodSection_total E₁ E₂ y t, h1, h2]

def biprodSectionInl {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X) :
    ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat) ⟶
      ((bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj ⋙
        CategoryTheory.forget AddCommGrpCat) where
  app y := TypeCat.ofHom (biprodSectionInlApp E₁ E₂ y)
  naturality := fun y y' f => by
    refine ConcreteCategory.hom_ext _ _ fun s₁ => ?_
    change biprodSectionInlApp E₁ E₂ y' ((bundleSectionSheaf X E₁).obj.map f s₁) =
      (bundleSectionSheaf X (stackFiniteLocallyFree_biprod E₁ E₂)).obj.map f
        (biprodSectionInlApp E₁ E₂ y s₁)
    apply biprodSection_ext E₁ E₂ y'
    · have hnat := NatTrans.naturality_apply (biprodSectionFst E₁ E₂) f
        (biprodSectionInlApp E₁ E₂ y s₁)
      refine (biprodSection_fst_inl E₁ E₂ y' _).trans (Eq.trans ?_ hnat.symm)
      exact (congrArg ((bundleSectionSheaf X E₁).obj.map f)
        (biprodSection_fst_inl E₁ E₂ y s₁)).symm
    · have hnat := NatTrans.naturality_apply (biprodSectionSnd E₁ E₂) f
        (biprodSectionInlApp E₁ E₂ y s₁)
      refine (biprodSection_snd_inl E₁ E₂ y' _).trans (Eq.trans ?_ hnat.symm)
      refine Eq.trans ?_ (congrArg ((bundleSectionSheaf X E₂).obj.map f)
        (biprodSection_snd_inl E₁ E₂ y s₁)).symm
      exact (map_zero ((bundleSectionSheaf X E₂).obj.map f).hom).symm

lemma biprodSectionInl_app_apply {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₁ : ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj y) :
    (biprodSectionInl E₁ E₂).app y s₁ = biprodSectionInlApp E₁ E₂ y s₁ := by rfl

lemma biprodSection_pair_fst {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₁ : (bundleSectionSheaf X E₁).obj.obj y)
    (s₂ : (bundleSectionSheaf X E₂).obj.obj y) :
    (biprodSectionFst E₁ E₂).app y
        (biprodSectionInlApp E₁ E₂ y s₁ + biprodSectionInrApp E₁ E₂ y s₂) = s₁ := by
  have hadd : (biprodSectionFst E₁ E₂).app y
      (biprodSectionInlApp E₁ E₂ y s₁ + biprodSectionInrApp E₁ E₂ y s₂) =
      (biprodSectionFst E₁ E₂).app y (biprodSectionInlApp E₁ E₂ y s₁) +
      (biprodSectionFst E₁ E₂).app y (biprodSectionInrApp E₁ E₂ y s₂) :=
    map_add (((PresheafOfModules.toPresheaf _).map
      (stackFiniteLocallyFree_biprod_fst E₁ E₂).val).app y).hom _ _
  rw [hadd, biprodSection_fst_inl, biprodSection_fst_inr, add_zero]

lemma biprodSection_pair_snd {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X)
    (y : X.toSchPseudofunctor.CoGrothendieckᵒᵖ)
    (s₁ : (bundleSectionSheaf X E₁).obj.obj y)
    (s₂ : (bundleSectionSheaf X E₂).obj.obj y) :
    (biprodSectionSnd E₁ E₂).app y
        (biprodSectionInlApp E₁ E₂ y s₁ + biprodSectionInrApp E₁ E₂ y s₂) = s₂ := by
  have hadd : (biprodSectionSnd E₁ E₂).app y
      (biprodSectionInlApp E₁ E₂ y s₁ + biprodSectionInrApp E₁ E₂ y s₂) =
      (biprodSectionSnd E₁ E₂).app y (biprodSectionInlApp E₁ E₂ y s₁) +
      (biprodSectionSnd E₁ E₂).app y (biprodSectionInrApp E₁ E₂ y s₂) :=
    map_add (((PresheafOfModules.toPresheaf _).map
      (stackFiniteLocallyFree_biprod_snd E₁ E₂).val).app y).hom _ _
  rw [hadd, biprodSection_snd_inl, biprodSection_snd_inr, zero_add]

end HodgeAtoms.Stack
